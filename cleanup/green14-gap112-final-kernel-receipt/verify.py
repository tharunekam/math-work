"""Verify the original final-job archive and its three review copies."""
import hashlib
import io
import json
from pathlib import Path
import tarfile
import zipfile


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, description):
    if not condition:
        raise ValueError(description)


def main():
    root = Path(__file__).resolve().parent
    archive = (root / "original-final.zip").read_bytes()
    require(digest(archive) == "988bd2ecc45dce81982c4a356b35d146b870418e2ae2f8ecc3d8faae414aeb7c",
            "GitHub Actions artifact digest")
    with zipfile.ZipFile(io.BytesIO(archive)) as job:
        verdict_bytes = job.read("assembly-verdict.json")
        require((root / "assembly-verdict.json").read_bytes() == verdict_bytes, "verdict copy")
        verdict = json.loads(verdict_bytes)
        require(verdict["leaf_theorems"] == 56 and verdict["applied_reductions"] == 19, "coverage")
        leaves = [n for shard in verdict["shard_artifacts"] for n in shard["receipts"]]
        require(len(leaves) == len(set(leaves)) == 56, "distinct leaf receipt IDs")
        require(verdict["head"] == "7c52df25e86868ff401457f8838751c24b3cd7e2", "source commit")
        require(verdict["official_batch_verdict"] is False, "supplemental status")
        bundle = job.read("linked-theorem.tar.gz")
        require(digest(bundle) == verdict["linked_theorem_sha256"], "linked theorem bundle")
        manifest = json.loads(job.read("linked-theorem.json"))
        with tarfile.open(fileobj=io.BytesIO(bundle), mode="r:gz") as tar:
            for name, expected in manifest["files"].items():
                data = tar.extractfile(name).read()
                require(digest(data) == expected, name)
                if name.endswith(".lean"):
                    require((root / name).read_bytes() == data, f"review copy of {name}")
        for step in ["link", "replay-final-module", "final-theorem"]:
            require(json.loads(job.read(f"{step}.invocation.json"))["exit_code"] == 0, step)
        require(verdict["kernel_replay_exit"] == 0, "kernel replay")
        require(job.read("replay-final-module.stdout") == job.read("replay-final-module.stderr") == b"",
                "kernel replay streams")
        messages = [json.loads(line) for line in job.read("final-theorem.stdout").splitlines()]
        expected_report = "'OMA.Green14Gap112' depends on axioms: [propext, Classical.choice, Quot.sound]"
        require(any(m["data"] == expected_report for m in messages), "transitive axiom report")
        warnings = [m for m in messages if m["severity"] == "warning"]
        require(len(warnings) == 2 and all(m["kind"] == "linter.style.moduleDocstring" for m in warnings),
                "audit warnings")
    print("Verified the Green14 gap-112 final archive, source copies, kernel replay and axiom report.")


if __name__ == "__main__":
    main()
