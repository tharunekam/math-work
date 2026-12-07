"""Replay both complete Green 14 stock runs from GitHub's original ZIPs.

For each of initial/ and fork/, provide unmodified REST responses named
jobs.json and artifacts.json and a ZIP named after each artifact's numeric ID.
Run from a checkout of the worker with python publication/check_archives.py
ARCHIVE_DIRECTORY OUTPUT_DIRECTORY. The selected source roles must pass both independent checks before writing output.
"""
import argparse
from io import BytesIO
import json
from pathlib import Path
from zipfile import ZipFile

from verify_receipt import require, verify


def read(path):
    return json.loads(path.read_bytes())


LEAF_ROLES = {'H1', 'H2', 'H3', 'H4'}


def roles_for_release(release):
    if release == 'all':
        return LEAF_ROLES | {'reduction'}
    if release == 'leaves':
        return LEAF_ROLES
    require(release in LEAF_ROLES | {'reduction'}, 'unknown source role')
    return {release}


def audit(root, archives, release):
    runs = read(root / "publication/hosted-jobs.json")
    bindings = read(root / "partition/verification.json")
    files = bindings["files"]
    require(len(files) == 5, "five scoped proof files required")
    phases = {"initial", "fork"}
    require(set(runs) == phases and bindings["head"], "two independent runs required")
    for phase in sorted(phases):
        run = runs[phase]
        here = archives / phase
        jobs = {job["id"]: job for job in read(here / "jobs.json")["jobs"]}
        artifacts = read(here / "artifacts.json")["artifacts"]
        indexed = {a["name"]: a for a in artifacts}
        require(len(indexed) == len(artifacts), "duplicate artifact name")
        for file, metadata in sorted(files.items()):
            path = Path(file)
            kind = "reduction" if path.parent.as_posix() == "reductions" else path.stem.rsplit(".", 1)[1]
            if kind not in roles_for_release(release):
                continue
            job = jobs[run["jobs"][kind]]
            require(job["name"] == "Stock checker for " + kind, "unexpected job name")
            require(job["status"] == "completed" and job["conclusion"] == "success", "job did not pass")
            require(job["run_id"] == run["run"], "job run")
            if "head_sha" in job:
                require(job["head_sha"] == run["commit"], "job revision")
            attempt = run["attempt"]
            if "run_attempt" in job:
                require(job["run_attempt"] == attempt, "job attempt")
            name = f"w9061560-h2-partition-{kind}-{run['commit']}-{attempt}"
            artifact = indexed[name]
            require(not artifact["expired"], "artifact expired")
            workflow = artifact["workflow_run"]
            require(workflow["id"] == run["run"] and workflow["head_sha"] == run["commit"], "artifact run")
            algorithm, digest = artifact["digest"].split(":", 1)
            require(algorithm == "sha256", "unknown archive digest")
            raw = (here / f"{artifact['id']}.zip").read_bytes()
            require(len(raw) == artifact["size_in_bytes"], "incomplete archive")
            fork = bindings["head"] if phase == "fork" else None
            result = verify(raw, digest, (root / "partition" / file).read_bytes(), file,
                            run["commit"], bindings["base"], fork)
            require(result["git_blob"] == metadata["git_blob"] and
                    result["source_sha256"] == metadata["sha256"] and
                    result["source_bytes"] == metadata["bytes"], "selected source mismatch")
            with ZipFile(BytesIO(raw)) as archive:
                verdict = archive.read("verdict.json")
                require(archive.read("lint.stderr").strip() == b"", "unexpected lint diagnostic")
            result.update(workflow_run=run["run"], job=job["id"], artifact=artifact["id"],
                          command=f"bash /repo/tools/check.sh {file} /out/verdict.json")
            yield (phase, kind, result, verdict)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--release", choices=["reduction", "leaves", "all", *sorted(LEAF_ROLES)], default="all")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    completed = list(audit(root, args.archives, args.release))
    required_roles = roles_for_release(args.release)
    require({(phase, role) for phase, role, _, _ in completed} ==
            {(phase, role) for phase in ("initial", "fork") for role in required_roles},
            "every selected source must pass both original hosted checks")
    for phase, kind, result, verdict in completed:
        output = args.output / phase / kind
        output.mkdir(parents=True, exist_ok=True)
        (output / "replay-receipt.json").write_text(json.dumps(result, indent=2) + "\n")
        (output / "verdict.json").write_bytes(verdict)


if __name__ == "__main__":
    main()
