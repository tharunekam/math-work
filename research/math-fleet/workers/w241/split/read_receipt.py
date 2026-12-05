"""Audit a W241 stock artifact, its source and pinned toolchain, and the clean commit when present."""
import argparse
import hashlib
import json
from pathlib import Path
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
MANIFEST = json.loads((HERE / "ready/manifest.json").read_bytes())
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = "axioms within propext, Classical.choice, Quot.sound"


def read(archive, group, digest, commit, clean=None, raw_verdict=None):
    if hashlib.sha256(archive.read_bytes()).hexdigest() != digest:
        raise ValueError("GitHub artifact SHA-256 mismatch")
    entry = (MANIFEST["reductions"] + MANIFEST["proofs"])[group]
    target = entry["path"]
    canonical = clean["base"] if clean else MANIFEST["canonical_base"]
    with ZipFile(archive) as packed:
        if len(set(packed.namelist())) != len(packed.namelist()):
            raise ValueError("duplicate ZIP member")

        def get(name):
            return packed.read(name).decode()

        if get("selected").splitlines() != [target]:
            raise ValueError("different selection")
        if get("revisions.txt").splitlines() != [canonical, FORMAL, MATHLIB, commit]:
            raise ValueError("different canonical, dependency or workflow revision")
        version = get("lean-version.txt").strip()
        if "4.33.1" not in version or LEAN not in version:
            raise ValueError("different Lean compiler")
        if clean:
            if get("clean-head.txt").strip() != clean["head"] or get("clean-tree.txt").strip() != clean["tree"]:
                raise ValueError("different clean commit or tree")
            if get("clean-diff.txt").splitlines() != ["A\t" + p for p in sorted(clean["files"])]:
                raise ValueError("different clean diff")
            if clean["files"][target]["sha256"] != entry["sha256"]:
                raise ValueError("clean manifest source differs from primary source")
        directory = Path(target).stem + "/"
        if get(directory + "source.sha256").split() != [entry["sha256"], "canonical/" + target]:
            raise ValueError("different checked source")
        command = get(directory + "command.txt").strip()
        if command != "bash /repo/tools/check.sh " + target + " /out/verdict.json":
            raise ValueError("different checker command")
        rc = int(get(directory + "checker.exit"))
        raw = packed.read(directory + "verdict.json")
        verdict = json.loads(raw)
        if verdict.get("file") != target or verdict.get("theorem") != entry["theorem"]:
            raise ValueError("different checked declaration")
        prerequisite = (MANIFEST["reductions"][0]["path"] if group else
                        "reductions/" + MANIFEST["problem"].rsplit(".", 1)[0] + ".lean")
        if verdict.get("prerequisite") != prerequisite:
            raise ValueError("different prerequisite")
        accepted = (rc == 0 and verdict.get("ok") is True and verdict.get("errors") == [] and
                    verdict.get("verdict") == "accepted" and ALLOWED in verdict.get("reason", ""))
        if raw_verdict:
            raw_verdict.parent.mkdir(parents=True, exist_ok=True)
            raw_verdict.write_bytes(raw)
        record = {"accepted": accepted, "file": target, "source_sha256": entry["sha256"],
                  "archive_sha256": digest, "command": command, "exit_code": rc, "lean_version": version,
                  "worker_commit": commit, "canonical_base": canonical, "mathlib": MATHLIB,
                  "formal_conjectures": FORMAL, "verdict_sha256": hashlib.sha256(raw).hexdigest(),
                  "verdict": verdict, "output": get(directory + "checker.log")}
        if clean:
            record.update(clean_commit=clean["head"], clean_tree=clean["tree"])
        return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("group", type=int, choices=range(5))
    parser.add_argument("sha256")
    parser.add_argument("commit")
    parser.add_argument("out", type=Path)
    parser.add_argument("--clean-metadata", type=Path)
    parser.add_argument("--raw-verdict", type=Path)
    args = parser.parse_args()
    clean = json.loads(args.clean_metadata.read_bytes()) if args.clean_metadata else None
    result = read(args.archive, args.group, args.sha256, args.commit, clean, args.raw_verdict)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(result["accepted"], result["file"], result["verdict"]["reason"])
