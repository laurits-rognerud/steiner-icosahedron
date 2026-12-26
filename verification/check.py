"""Audit this module port against the exact v1.0.0 archive and check both manifests."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import re
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PROJECT = ROOT / "proof"
SNAPSHOT = HERE / "rebuild" / "Steiner-Reviewed-Lean.zip"
V1_DIGEST = "94767fd3bbe5353d92010e720d16e46c0a6976145eeeef779e64b46d3e7eead3"


def require(condition, message):
    if not condition:
        raise SystemExit(f"FAIL. {message}")


def sha256(stream):
    h = hashlib.sha256()
    for data in iter(lambda: stream.read(1024 * 1024), b""):
        h.update(data)
    return h.hexdigest()


def checked_file(path, expected):
    require(path.is_file() and not path.is_symlink(), f"Missing or linked file {path}")
    with path.open("rb") as stream:
        require(sha256(stream) == expected, f"Digest mismatch for {path}")


def port(name, text):
    """The only allowed edits to the 215 Lean sources in the archived project."""
    if name.startswith("Isoperimetric/"):
        text = "/- Modified on 26 December 2026 to use Lean modules and public imports. -/\n" + text
    pos = list(re.finditer(r"^import [^\n]+\n", text, re.M))[-1].end()
    header = "module\n\n" + re.sub(r"^import ", "public import ", text[:pos], flags=re.M)
    if name == "SteinerScalar/Line.lean":
        header += "public import Mathlib.Analysis.SpecialFunctions.Sqrt\n"
    if name == "scripts/Counts.lean":
        header += "public meta import SteinerScalar\n"
    body = text[pos:]
    if not body.strip():
        return header
    if name == "SteinerVolume/Frame.lean":
        body = body.replace("private def baseFrame", "def baseFrame").replace("private def axis", "def axis")
    if name == "SteinerTriangle/Flat.lean":
        orig = "  exact Measure.addHaar_affineSubspace volume L hn"
        body = body.replace(orig, """  let : (volume : Measure Pt).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
""" + orig, 1)
    expose = re.search(r"^(?:noncomputable |protected )?(?:def|abbrev|instance|structure|inductive) ", body, re.M)
    visibility = "@[expose] public section" if expose else "public section"
    return header + "\n" + visibility + "\n\n" + body.lstrip("\n")


def verify_manifest(directory):
    files = set()
    for line in (directory / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        path = (ROOT if directory == HERE else directory) / name
        require(name not in files, f"Duplicate entry {name}")
        checked_file(path, digest)
        files.add(name)
    return files


def check_project(report):
    verify_manifest(HERE)
    files = verify_manifest(PROJECT)
    require(report["source_sha256"] == V1_DIGEST and report["files_rechecked"] == 251,
            "Incorrect v1.0.0 reference record")
    checked_file(SNAPSHOT, V1_DIGEST)
    with zipfile.ZipFile(SNAPSHOT) as archive:
        prefix = SNAPSHOT.stem + "/"
        old = {p[len(prefix):] for p in archive.namelist() if p.startswith(prefix) and p.endswith(".lean")}
        require(len(old) == 215, "Wrong number of v1.0.0 Lean files")
        for name in sorted(old):
            expected = port(name, archive.read(prefix + name).decode())
            require((PROJECT / name).read_bytes() == expected.encode(), f"Unexpected source edit in {name}")
        for name in ("lean-toolchain", "lake-manifest.json"):
            require((PROJECT / name).read_bytes() == archive.read(prefix + name), f"Changed pin in {name}")
    actual = {p.relative_to(PROJECT).as_posix() for p in PROJECT.rglob("*.lean")
              if ".lake" not in p.relative_to(PROJECT).parts}
    require(actual == old | {"Challenge.lean", "Solution.lean"} == {n for n in files if n.endswith(".lean")},
            "Unexpected Lean file list")
    print("Port matches all 215 original Lean sources under the documented edits. Two comparison files added.")
    cfg = json.loads((PROJECT / "comparator.json").read_text())
    names = ["SteinerPalomar.fixed_area", "SteinerPalomar.sharp", "SteinerPalomar.fixed_volume"]
    require(cfg["theorem_names"] == names and not cfg["definition_names"] and
            cfg["challenge_module"] == "Challenge" and cfg["solution_module"] == "Solution" and
            set(cfg["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}, "Comparator config")
    a, b = [(PROJECT / f"{module}.lean").read_text() for module in ("Challenge", "Solution")]
    signatures = lambda text: re.findall(r"^theorem .*? := by$", text, flags=re.M | re.S)
    require(signatures(a) == signatures(b) and len(signatures(a)) == 3, "Signature text mismatch")
    require(a.count("  sorry") == 3 and "sorry" not in b and "import Challenge" not in b,
            "Unexpected placeholder or import")
    print("The three declaration headers agree as text. Only a Lean replay checks elaboration and proofs.")


def check_record(record):
    r = record["report"]
    require(record["build"]["status"] == "SUCCESS" and r["all_hashes_match"] is True,
            "Missing successful build result")
    require(r["fresh_replay"] == "SteinerRigid passed", "Fresh replay did not pass")
    manifest = json.loads((PROJECT / "lake-manifest.json").read_text())
    require([p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"] == [r["mathlib"]],
            "Mathlib revision mismatch")
    require(r["lean"] == (PROJECT / "BUILD.txt").read_text().splitlines()[0], "Lean version mismatch")
    allowed = {"Classical.choice", "Quot.sound", "propext"}
    require(set(r["allowed_axioms"]) == allowed, "Unexpected axiom list")
    for key, folder, log, count in [("Base", "scripts", "NANODA.txt", 54188),
                                    ("Scope", "Review", "Review/Nanoda.txt", 55087)]:
        cfg = json.loads((PROJECT / folder / "nanoda.json").read_text())
        require(set(cfg["permitted_axioms"]) == allowed and cfg["unpermitted_axiom_hard_error"] is True,
                f"{key} axiom policy differs")
        result = r["exports"][key]
        require(result["sha256"] == result["reference"] and result["matches"] is True
                and result["lean_exit"] == result["nanoda_exit"] == 0, f"{key} result mismatch")
        text = (PROJECT / log).read_text()
        require(result["declarations"] == count and
                f"Checked {count} declarations with no errors" in text, f"{key} count mismatch")
        require(result["roots"] and all("theorem " + name + " " in text and name in cfg["pp_declars"]
                                        for name in result["roots"]), f"{key} root mismatch")
        print(f"{key} v1.0.0 record agrees with the checker output for {count:,} declarations.")


def check_exports(folder, results):
    for key, names in [("Base", ["Base.export", "Steiner.export"]), ("Scope", ["Scope.export"])]:
        paths = [folder / n for n in names if (folder / n).is_file()]
        require(paths, f"Missing {key} export in {folder}")
        for path in paths:
            checked_file(path, results[key]["sha256"])
            print(f"{path.name} matches the recorded SHA-256 digest.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--rebuild", action="store_true", help="Run the full Linux rebuild and proof checks")
    group.add_argument("--exports", type=Path, help="Check v1.0.0 exports from this directory")
    args = parser.parse_args()
    record = json.loads((HERE / "verified.json").read_text())
    check_project(record["report"])
    check_record(record)
    if args.exports:
        check_exports(args.exports, record["report"]["exports"])
    sys.stdout.flush()
    subprocess.run([sys.executable, "Review/check_geometry.py"], cwd=PROJECT, check=True)
    if args.rebuild:
        subprocess.run(["bash", "Review/replay.sh"], cwd=PROJECT, check=True)
    else:
        print("Offline audit passed. No Lean execution. Use --rebuild for the migrated project.")


if __name__ == "__main__":
    main()
