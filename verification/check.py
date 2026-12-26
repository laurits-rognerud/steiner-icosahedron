"""Compare the checkout with the reviewed project and its recorded results."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PROJECT = ROOT / "proof"
SNAPSHOT = HERE / "rebuild" / "Steiner-Reviewed-Lean.zip"
RUNNER = HERE / "rebuild" / "verify.py"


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


def check_project(report):
    for line in (HERE / "SHA256SUMS").read_text().splitlines():
        expected, name = line.split("  ", 1)
        checked_file(ROOT / name, expected)
    checked_file(SNAPSHOT, report["source_sha256"])
    files = {}
    for line in (PROJECT / "SHA256SUMS").read_text().splitlines():
        expected, name = line.split("  ", 1)
        require(name not in files, f"Duplicate entry {name}")
        files[name] = expected
    require(len(files) == report["files_rechecked"] == 251, "Unexpected manifest size")
    with zipfile.ZipFile(SNAPSHOT) as archive:
        wanted = {SNAPSHOT.stem + "/" + name for name in [*files, "SHA256SUMS"]}
        require(len(archive.namelist()) == len(wanted) and set(archive.namelist()) == wanted,
                "Archive member list differs from the manifest")
        for name in [*files, "SHA256SUMS"]:
            path = PROJECT / name
            if name in files:
                checked_file(path, files[name])
            require(path.read_bytes() == archive.read(SNAPSHOT.stem + "/" + name),
                    f"Checkout differs from the archived file {name}")
    actual = {p.relative_to(PROJECT).as_posix() for p in PROJECT.rglob("*.lean")
              if ".lake" not in p.relative_to(PROJECT).parts}
    require(actual == {n for n in files if n.endswith(".lean")}, "Unexpected Lean file list")
    print(f"Source matches the reviewed archive. {len(files)} files, {len(actual)} Lean files.")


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
        print(f"{key} record agrees with the checker output for {count:,} declarations.")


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
    group.add_argument("--exports", type=Path, help="Check uncompressed exports from this directory")
    args = parser.parse_args()
    record = json.loads((HERE / "verified.json").read_text())
    check_project(record["report"])
    check_record(record)
    if args.exports:
        check_exports(args.exports, record["report"]["exports"])
    sys.stdout.flush()
    if args.rebuild:
        subprocess.run([sys.executable, str(RUNNER)], cwd=ROOT, check=True)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run([sys.executable, str(RUNNER), "--preflight"], cwd=tmp, check=True)
        print("Offline checks passed. Use --rebuild to run Lean and Nanoda.")


if __name__ == "__main__":
    main()
