"""Archive exact W249 kernel receipts from its fixed, original GitHub Actions run."""
import hashlib
import io
import json
import re
import subprocess
import time
import zipfile
from pathlib import Path

REPO = "tharunekam/math-work"
BRANCH = "research/math-fleet/w249"
RUN = 47518798756
WORKFLOW = "61e5f4ec2001d6c1eb118f85763ee6dbd4301be5"
PREFIX = Path("research/math-fleet/workers/w249/checks/kernel") / str(RUN)


def command(*args, **options):
    return subprocess.run(args, check=True, stdout=subprocess.PIPE, **options).stdout


def api(path):
    return json.loads(command("gh", "api", f"repos/{REPO}/{path}"))


def capture(artifact, number):
    archive = command("gh", "api", f"repos/{REPO}/actions/artifacts/{artifact['id']}/zip")
    digest = "sha256:" + hashlib.sha256(archive).hexdigest()
    if digest != artifact["digest"] or len(archive) != artifact["size_in_bytes"]:
        raise ValueError("Immutable artifact digest or byte length mismatch")
    files = {}
    with zipfile.ZipFile(io.BytesIO(archive)) as zipped:
        for member in zipped.infolist():
            if member.is_dir():
                continue
            key = member.filename
            if key in files or not re.fullmatch(r"(results|rounds/" + str(number) + r")/[A-Za-z0-9_-]+\.(txt|sha|log|json)", key):
                raise ValueError(f"Unexpected receipt member {key!r}")
            files[key] = zipped.read(member).decode("utf-8")
    folder = f"rounds/{number}/"
    revision, tree = files[folder + "revision.txt"].splitlines()
    if not all(re.fullmatch(r"[0-9a-f]{40}", value) for value in (revision, tree)):
        raise ValueError("Incorrect module revision")
    status = json.loads(files[folder + "status.json"])
    result = files[folder + "result.txt"].strip()
    if not status or result not in {"failed", "passed"}:
        raise ValueError("Missing completed module results")
    if files["results/work.sha"].strip() != WORKFLOW:
        raise ValueError("Unexpected workflow checkout")
    if files["results/formal.sha"].strip() != "9097e2f90e66d2f6244209cb1c07f7120d17ec53":
        raise ValueError("Unexpected formal-conjectures checkout")
    receipt = {
        "run_id": RUN, "round": number, "workflow_commit": WORKFLOW, "proof_commit": revision,
        "proof_tree": tree, "result": result, "artifact_id": artifact["id"],
        "archive_digest": digest, "archive_size": len(archive), "files": files,
    }
    return (json.dumps(receipt, indent=2, ensure_ascii=False) + "\n").encode()


def persist(number, receipt):
    target = PREFIX / f"round-{number}.json"
    for attempt in range(10):
        command("git", "fetch", "--quiet", "--no-tags", "--depth=1", "origin", f"refs/heads/{BRANCH}")
        command("git", "switch", "--quiet", "--detach", "FETCH_HEAD")
        exists = subprocess.run(["git", "cat-file", "-e", f"HEAD:{target}"], stderr=subprocess.DEVNULL)
        if exists.returncode == 0:
            if command("git", "show", f"HEAD:{target}") != receipt:
                raise ValueError("Archived receipt differs from the original ZIP")
            return
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(receipt)
        command("git", "add", "--sparse", "--", str(target))
        command("git", "commit", "-m", f"W249 MO270482: archive exact pinned kernel round {number} logs and source hashes")
        pushed = subprocess.run(["git", "push", "origin", f"HEAD:refs/heads/{BRANCH}"])
        if pushed.returncode == 0:
            return
        time.sleep(2 + attempt)
    raise RuntimeError("Could not fast-forward the worker branch")


def main():
    command("git", "config", "user.name", "github-actions[bot]")
    command("git", "config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
    seen = set()
    for _ in range(150):
        run = api(f"actions/runs/{RUN}")
        if run["head_sha"] != WORKFLOW or run["path"] != ".github/workflows/w249-tableaux.yml":
            raise ValueError("Unexpected original run identity")
        artifacts = api(f"actions/runs/{RUN}/artifacts?per_page=100")["artifacts"]
        for artifact in artifacts:
            match = re.fullmatch(rf"w249-modules-{WORKFLOW}-round-([123])", artifact["name"])
            if match and artifact["id"] not in seen:
                number = int(match[1])
                persist(number, capture(artifact, number))
                seen.add(artifact["id"])
        if run["status"] == "completed":
            if not seen:
                raise RuntimeError("No original checker artifacts are available")
            return
        time.sleep(20)
    raise TimeoutError("Original run did not finish within the archive window")


if __name__ == "__main__":
    main()
