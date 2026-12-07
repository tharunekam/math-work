"""Check the 82 explicit absolute counts using the completed common graph.

Invoke in the pinned Formal Conjectures and Mathlib workspace after the original
all-five/outer-82 run has a successful artifact and its GitHub digest is recorded.
"""
import argparse
import hashlib
import json
import pathlib
import re
import shutil
import subprocess
import sys
from zipfile import ZipFile

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "all-82"))
import check_inputs as checker


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def read_one(archive, suffix):
    names = [n for n in archive.namelist() if n == suffix or n.endswith("/" + suffix)]
    if len(names) != 1:
        raise ValueError((suffix, names))
    return archive.read(names[0])


def exact_checkout(root, expected):
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    if head != expected:
        raise ValueError(f"checkout mismatch at {root}: {head}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("archive", type=pathlib.Path)
    parser.add_argument("metadata", type=pathlib.Path,
                        help="Unedited GitHub Actions artifact metadata for the successful common graph")
    args = parser.parse_args()
    metadata = json.loads(args.metadata.read_bytes())
    run = metadata["workflow_run"]
    # The completed original run is re-read before its derived graph can be used.
    endpoint = "repos/tharunekam/math-work/actions/"
    live_run = json.loads(subprocess.check_output(["gh", "api", endpoint+"runs/47767132433"]))
    live_artifact = json.loads(subprocess.check_output(["gh", "api", endpoint+"artifacts/"+str(metadata["id"])]))
    for key in ("id", "digest", "size_in_bytes", "name", "workflow_run"):
        if live_artifact[key] != metadata[key]:
            raise ValueError("Artifact metadata mismatch: "+key)
    if (live_run["conclusion"] != "success" or live_run["status"] != "completed"
            or live_run["head_branch"] != "research/math-fleet/w844"
            or live_run["path"] != ".github/workflows/w844-all-five-join.yml"
            or live_run["head_sha"] != run["head_sha"]
            or metadata["name"] != "w844-five-ranks-47767132433-"+str(live_run["run_attempt"])):
        raise ValueError("Original five-to-82 verification has not succeeded")
    if (run["id"] != 47767132433 or run["head_sha"] != "d34a1d604187a3f821d7d9936e937908974290d4"
            or not re.fullmatch(r"w844-five-ranks-47767132433-[1-9]\d*", metadata["name"])):
        raise ValueError("Unexpected original common graph")
    with args.archive.open("rb") as stream:
        archive_sha = hashlib.file_digest(stream, "sha256").hexdigest()
    if (metadata["digest"] != "sha256:" + archive_sha
            or args.archive.stat().st_size != metadata["size_in_bytes"]):
        raise ValueError("The archive does not match its GitHub digest and size")
    exact_checkout(checker.FORMAL, checker.SPEC["formal"])
    exact_checkout(checker.FORMAL / ".lake/packages/mathlib", checker.SPEC["mathlib"])
    lean = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in lean:
        raise ValueError("Wrong compiler: " + lean)

    checker.RESULTS = checker.ROOT / "results/explicit-82"
    checker.RESULTS.mkdir(parents=True, exist_ok=True)
    checker.OUT.mkdir(parents=True, exist_ok=True)
    formal_module = checker.OUT / "FormalConjectures/OEIS/247824.olean"
    checker.run("FormalStatement", ["lake", "build", "FormalConjectures.OEIS.«247824»"], [formal_module])
    with ZipFile(args.archive) as inputs:
        inv = json.loads(read_one(inputs, "outer-82/complete-object-sha256.json"))
        if inv != json.loads(read_one(inputs, "all-five/object-sha256.json")):
            raise ValueError("The final two module inventories disagree")
        result = json.loads(read_one(inputs, "outer-82/W844AllResidualRanks.json"))
        final = "W844AllResidualRanks.olean"
        if (result["exit"] != 0 or result["objects"] != {final: inv[final]}
                or "W844AllResidualRanks.registered" not in result["axioms"]
                or set(result["axioms"]["W844AllResidualRanks.registered"]) - checker.ALLOWED):
            raise ValueError("Missing or unapproved final registered 82-rank proof")
        whole = json.loads(read_one(inputs, "all-five/whole-kernel.json"))
        if whole["exit"] != 0 or inv["W844AllEndpoints.olean"] != whole["olean_sha256"]:
            raise ValueError("The common five-endpoint theorem is missing")
        for relative, expected in inv.items():
            if not re.fullmatch(r"(?:OMAReductions/)?[A-Za-z0-9_]+\.olean", relative):
                raise ValueError("Unexpected object name: " + relative)
            source = read_one(inputs, "all-five/objects/" + relative)
            if sha(source) != expected:
                raise ValueError("Object hash mismatch: " + relative)
            path = checker.OUT / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(source)

    module = "W844AllNumericalRanks"
    source = (HERE / (module + ".lean")).read_bytes()
    if git_blob(source) != "85358c7b56d1c8eed114fc8d105d9bbab3d76c2c":
        raise ValueError("Explicit rank table source differs")
    names = [module + ".counts", module + ".arguments_match"]
    checker.compile_module(module, source, names)
    shutil.copy2(checker.OUT / (module + ".olean"), checker.RESULTS)
    (checker.RESULTS / "original-inputs.json").write_text(json.dumps({
        "run": live_run["id"], "attempt": live_run["run_attempt"], "checked_worker": live_run["head_sha"],
        "artifact": metadata["id"], "artifact_sha256": archive_sha,
        "compiler": lean, "formal": checker.SPEC["formal"], "mathlib": checker.SPEC["mathlib"],
        "objects": inv, "source_blob": git_blob(source), "source_sha256": sha(source),
        "original_registered_declaration": "W844AllResidualRanks.registered",
        "explicit_declarations": names,
    }, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
