"""Retain the original strict compiler records after checking sources, objects and output in the Actions archive."""
from hashlib import sha1, sha256
from io import BytesIO
import json
from pathlib import Path
from runpy import run_path
import subprocess
from zipfile import ZipFile

SHARED = run_path(str(Path(__file__).with_name("archive_worker_receipt.py")))
BASE = "research/math-fleet/workers/w843/verification/"
VERIFICATION = Path(__file__).resolve().parents[1] / "verification"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def validate(receipt):
    archive = receipt["archive"]
    run, source, gap = receipt["run"], receipt["source_commit"], receipt["gap"]
    artifact = archive["id"]
    meta = SHARED["gh"]("actions/artifacts/" + str(artifact))
    if (meta["digest"], meta["workflow_run"]["id"], meta["workflow_run"]["head_sha"]) != (
            archive["digest"], run, source):
        raise ValueError("original Actions object differs")
    packet = subprocess.check_output(["gh", "api", "repos/" + SHARED["REPO"]
                                      + "/actions/artifacts/" + str(artifact) + "/zip"])
    if len(packet) != archive["bytes"] or "sha256:" + sha256(packet).hexdigest() != archive["digest"]:
        raise ValueError("complete ZIP digest differs")
    with ZipFile(BytesIO(packet)) as z:
        if z.testzip() is not None:
            raise ValueError("invalid CRC")
        raw = z.read("kernel.json")
        kernel = json.loads(raw)
        if (kernel["worker_commit"], kernel["gap"], kernel["exit"], kernel["complete"], kernel["fresh_replay"]) != (
                source, gap, 0, True, "byte-identical"):
            raise ValueError("original kernel scope differs")
        if kernel["lean_version"] != receipt["lean"]:
            raise ValueError("Lean distribution differs")
        accepted = {}
        if set(kernel["modules"]) != {row["name"] for row in receipt["modules"]}:
            raise ValueError("compiled module set differs")
        for module, info in kernel["modules"].items():
            blob = z.read("sources/" + module + ".lean")
            actual = sha1(b"blob " + str(len(blob)).encode() + b"\0" + blob).hexdigest()
            if (actual, sha256(blob).hexdigest()) != (info["source_git_blob"], info["source_sha256"]):
                raise ValueError("source hash differs: " + module)
            if info["exit"] or info["stderr"] or "-DwarningAsError=true" not in info["command"]:
                raise ValueError("invalid compiler command or result: " + module)
            if "sorryAx" in info["stdout"] or "warning:" in info["stdout"]:
                raise ValueError("unclean compiler output")
            for name, axioms in info["axioms"].items():
                if set(axioms) - ALLOWED or name in accepted:
                    raise ValueError("invalid axiom report for " + name)
                accepted[name] = sorted(axioms)
            if module + ".olean" not in info["objects"]:
                raise ValueError("ordinary compiled object missing: " + module)
            for name, expected in info["objects"].items():
                if sha256(z.read("objects/" + name)).hexdigest() != expected:
                    raise ValueError("compiled object digest differs: " + name)
        expected = {row["name"]: sorted(row["axioms"]) for row in receipt["reports"]}
        if accepted != expected:
            raise ValueError("complete original declaration reports differ")
    return raw, artifact, gap, run


def main():
    for file in sorted(VERIFICATION.glob("strict-component*-*.json")):
        receipt = json.loads(file.read_bytes())
        if receipt.get("run") != 47600060518 or receipt.get("gap") not in (8, 9, 10):
            continue
        raw, artifact, gap, run = validate(receipt)
        target = BASE + f"component{gap}-{run}-original-kernel.json"
        result = SHARED["preserve"](raw, artifact, target,
            f"W843: archive complete original Lean command, output and object digests for gap {gap}")
        print(json.dumps(result, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
