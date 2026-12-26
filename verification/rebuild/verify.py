#!/usr/bin/env python3
"""Run with Python 3.9+ on clean Linux with Git, curl and Elan. See README.md."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import time
import zipfile

BUNDLE = Path(__file__).resolve().parent
SOURCE = "Steiner-Reviewed-Lean"
SOURCE_SHA = "94767fd3bbe5353d92010e720d16e46c0a6976145eeeef779e64b46d3e7eead3"
LEAN_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
JOBS = [
    ("Base", "SteinerRigid", ["SteinerRigid.steiner", "SteinerRigid.fixed_volume"],
     "scripts/nanoda.json", 54188, "b29dbf93680bfd903d5680c35aa5250deefd4322357033ff263185a61814f258"),
    ("Scope", "SteinerScopeAudit", ["SteinerScope.original", "SteinerBoundary.sharp",
     "SteinerBoundary.minimum", "SteinerScope.well_defined"], "Review/nanoda.json",
     55087, "6a4df5e8e8e4a1016a83006839a212c474ff9c7678f8b3ad1da5934342333e51")
]

def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1048576), b""):
            h.update(chunk)
    return h.hexdigest()

def check_sources(root):
    sums = (root/"SHA256SUMS").read_text().splitlines()
    for entry in sums:
        checksum, name = entry.split("  ", 1)
        require(digest(root/name) == checksum, "Source differs: " + name)
    for _, _, roots, cfg, _, _ in JOBS:
        conf = json.loads((root/cfg).read_text())
        require(set(conf["permitted_axioms"]) == AXIOMS and
                conf["unpermitted_axiom_hard_error"] is True and
                set(roots) <= set(conf["pp_declars"]), "Unexpected checker configuration")
    return len(sums)

def prepare(dest):
    src = BUNDLE / (SOURCE + ".zip")
    require(digest(src) == SOURCE_SHA, "Unexpected source archive. Stopping before extraction.")
    with zipfile.ZipFile(src) as archive:
        archive.extractall(dest)
    root = dest / SOURCE
    require(not (root/".lake").exists() and not any(root.rglob("*.olean")),
            "Unexpected compiled input")
    print("Verified source archive and", check_sources(root), "files. No project build cache.")
    return root

def check_axioms(path, names):
    entries = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", path.read_text()))
    for name in names:
        used = {s.strip() for s in entries.get(name, "").split(",")}
        require(used == AXIOMS, "Missing or unexpected axiom report for " + name)

def check_nanoda(path, count, roots):
    out = path.read_text()
    require("Checked %d declarations with no errors" % count in out, "Unexpected Nanoda summary")
    for t in roots:
        require("theorem " + t + " " in out, "Nanoda did not print " + t)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--preflight", action="store_true",
                    help="Verify sources and exact geometry offline. Do not build or check Lean.")
    args = ap.parse_args()
    dest = Path(tempfile.mkdtemp(prefix="steiner-check-", dir=str(Path.cwd())))
    print("Run directory", dest, flush=True)
    root = prepare(dest)
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "ELAN_TOOLCHAIN", "LEAN_SYSROOT",
                "LAKE_PACKAGES_DIR", "LAKE_OVERRIDE_LEAN", "LAKE_BUILD_DIR"):
        env.pop(key, None)
    env["LEAN_NUM_THREADS"] = env.get("LEAN_NUM_THREADS", "3")
    logfile = dest/"steps.log"

    def run(label, *cmd, inp=None, binary=None, single=False):
        print("Running", label, flush=True)
        t = time.monotonic()
        with logfile.open("a") as log:
            print(label, *cmd, file=log)
        child_env = dict(env)
        if single:
            child_env["LEAN_NUM_THREADS"] = "1"
        out = dest/(label+".txt")
        with out.open("wb") as log, (inp or Path(os.devnull)).open("rb") as stdin:
            if binary:
                with binary.open("wb") as target:
                    result = subprocess.run(cmd, cwd=root, stdin=stdin, env=child_env,
                                            stdout=target, stderr=log)
            else:
                result = subprocess.run(cmd, cwd=root, stdin=stdin, env=child_env,
                                        stdout=log, stderr=subprocess.STDOUT)
        elapsed = round(time.monotonic()-t, 2)
        with logfile.open("a") as log:
            print("exit", result.returncode, "seconds", elapsed, file=log)
        if result.returncode:
            print(out.read_text(errors="replace")[-2000:], file=sys.stderr)
            raise RuntimeError(f"{label} failed. See {out}")
        print("  OK", elapsed, "seconds", flush=True)
        return out

    run("geometry", sys.executable, "Review/check_geometry.py")
    if args.preflight:
        print("PREFLIGHT ONLY. No Lean verification was performed.")
        return
    for app in ("lean", "lake", "git", "curl"):
        require(shutil.which(app), "Missing " + app + ". See README.md")
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    if soft != resource.RLIM_INFINITY and soft < 64 * 1024**2:
        resource.setrlimit(resource.RLIMIT_STACK, (64 * 1024**2, hard))
    version = run("lean-version", "lean", "--version").read_text().strip()
    require(LEAN_COMMIT in version and "4.35.0" in version, "Unexpected Lean version: "+version)
    run("lake-version", "lake", "--version")
    # Use Mathlib's public cache only for the imported dependency closure.
    mods = sorted({m for f in root.rglob("*.lean") for m in
                   re.findall(r"^import (Mathlib\.[\w.]+)", f.read_text(), re.M)})
    require(len(mods) == 30, "Unexpected dependency scan")
    run("cache", "lake", "exe", "cache", "get", *mods)
    gitrev = run("mathlib-commit", "git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD")
    require(gitrev.read_text().strip() == "56a005855ea17e0b0958f73ec801ae140b0a1679",
            "Mathlib differs from the release")
    run("mathlib", "lake", "build", "Mathlib.Analysis.Convex.KreinMilman",
        "Mathlib.Geometry.Euclidean.Volume.Measure", "Mathlib.Analysis.Convex.Measure",
        "Mathlib.Data.Set.Card")
    out = Path(".lake/build/lib/lean")
    (root/out).mkdir(parents=True, exist_ok=True)
    def compile_module(name):
        return run(name, "lake", "env", "lean", "-o", str(out/(name+".olean")), name+".lean")
    compile_module("HistoricQuestion")
    run("build", "lake", "build", "SteinerRigid")
    result = run("result", "lake", "env", "lean", "scripts/Result.lean")
    check_axioms(result, JOBS[0][2])
    run("audit", sys.executable, "scripts/check.py")
    scope = compile_module("SteinerScopeAudit")
    check_axioms(scope, JOBS[1][2])
    answer = compile_module("HistoricAnswer")
    check_axioms(answer, ["answerToIcosahedralQuestion"])
    run("bridge-replay", "lake", "env", "leanchecker", "--verbose",
        "HistoricQuestion", "SteinerScopeAudit", "HistoricAnswer", single=True)
    report = {"source_sha256": SOURCE_SHA, "lean": version, "mathlib": gitrev.read_text().strip(),
              "allowed_axioms": sorted(AXIOMS), "exports": {}}
    for name, module, roots, config, count, expected in JOBS:
        data = dest/(name+".export")
        run(name+"-export", "lake", "env", "leanexport", module, "--", *roots,
            binary=data, single=True)
        actual = digest(data)
        print(name, actual, "matches reference" if actual==expected else "DIFFERS from reference")
        leanlog = run(name+"-lean", "lake", "env", "leanchecker", "--from-export", str(data), single=True)
        require("Lean default kernel accepts the solution" in leanlog.read_text(),
                "Missing Lean kernel acceptance")
        log = run(name+"-nanoda", "lake", "env", "nanoda_bin", config, inp=data)
        check_nanoda(log, count, roots)
        report["exports"][name] = dict(sha256=actual, reference=expected, matches=actual==expected,
                                       declarations=count, lean_exit=0, nanoda_exit=0, roots=roots)
    fresh = run("fresh", "lake", "env", "leanchecker", "--fresh", "--verbose", "SteinerRigid", single=True)
    require("replaying SteinerRigid with --fresh" in fresh.read_text(), "No fresh replay reported")
    report["fresh_replay"] = "SteinerRigid passed"
    report["files_rechecked"] = check_sources(root)
    report["all_hashes_match"] = all(x["matches"] for x in report["exports"].values())
    (dest/"report.json").write_text(json.dumps(report, indent=2)+"\n")
    print("Report", dest/"report.json")
    require(report["all_hashes_match"], "Checkers passed, but export bytes differ. Inspect before claiming exact reproduction.")
    print("PASS. Both new exports matched and passed both checkers. Fresh replay passed.")

if __name__ == "__main__":
    main()
