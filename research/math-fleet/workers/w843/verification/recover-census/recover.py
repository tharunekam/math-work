"""Recover the remaining original census bytes and replay the guarded heartbeat."""
import base64
import datetime as dt
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import subprocess
import sys
import tempfile
from urllib.error import HTTPError
from urllib.parse import urlencode
from urllib.request import Request, urlopen
from zipfile import ZipFile

ROOT = Path.cwd()
WORK = ROOT / "work"
WORKER = "research/math-fleet/workers/w843"
BRANCH = "research/math-fleet/w843"
CENSUS = WORKER + "/verification/census-47718359732"
HARNESS = ROOT / "harness" / WORKER
RESULT = ROOT / "result"


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def encode(data):
    return (json.dumps(data, ensure_ascii=False, indent=2) + "\n").encode()


def git(*arguments, check=True):
    result = subprocess.run(
        ["git", "-C", str(WORK), *arguments],
        capture_output=True, text=True, encoding="utf-8", check=check,
    )
    return result.stdout.strip() if check else result


def read_pinned(ref, path):
    url = "https://api.github.com/repos/tharunekam/math-work/contents/" + path
    request = Request(
        url + "?" + urlencode({"ref": ref}),
        headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"],
                 "Accept": "application/vnd.github+json",
                 "User-Agent": "W843 original Python replay"},
    )
    with urlopen(request, timeout=60) as response:
        metadata = json.load(response)
    raw = base64.b64decode(metadata["content"])
    if git_blob(raw) != metadata["sha"]:
        raise ValueError("immutable Git content differs for " + path)
    return raw, metadata["sha"]


def original_heartbeat():
    transaction = json.loads(
        (HARNESS / "operations/heartbeat-20261207-054826.json").read_bytes()
    )
    before, before_blob = read_pinned(
        transaction["previous_head"], "research/agent-operations/CONTROL.json"
    )
    legacy, legacy_blob = read_pinned(
        transaction["legacy_head"], "research/math-fleet/CONTROL.json"
    )
    planner, planner_blob = read_pinned(
        transaction["original_planner_main"], "tools/agent_claims.py"
    )
    after, after_blob = read_pinned(
        transaction["commit"], "research/agent-operations/CONTROL.json"
    )
    if (before_blob != transaction["previous_blob"]
            or legacy_blob != transaction["legacy_blob"]
            or planner_blob != transaction["original_planner_blob"]
            or after_blob != transaction["new_blob"]):
        raise ValueError("the archived heartbeat inputs differ")
    with tempfile.TemporaryDirectory() as temporary:
        folder = Path(temporary)
        for name, raw in {
            "agent_claims.py": planner, "before.json": before, "legacy.json": legacy,
            "action.json": encode(transaction["action"]),
        }.items():
            (folder / name).write_bytes(raw)
        command = [
            sys.executable, "-I", "agent_claims.py",
            "--state", "before.json", "--action", "action.json",
            "--head", transaction["previous_head"], "--blob", before_blob,
            "--legacy-state", "legacy.json",
            "--legacy-head", transaction["legacy_head"], "--legacy-blob", legacy_blob,
        ]
        replay = subprocess.run(command, cwd=folder, capture_output=True, check=True)
    actual = json.loads(replay.stdout)
    if replay.stderr or actual["content"].encode() != after or actual["new_blob"] != after_blob:
        raise ValueError("the original Python planner disagrees with the archived transition")
    return {
        WORKER + "/operations/heartbeat-20261207-054826-original-proposal.json": replay.stdout,
        WORKER + "/operations/heartbeat-20261207-054826-original-replay.json": encode({
            "status": "ACTUAL_ORIGINAL_PYTHON_REPLAY_BYTE_IDENTICAL",
            "command": command,
            "exit": replay.returncode,
            "stdout_sha256": sha256(replay.stdout),
            "stderr_sha256": sha256(replay.stderr),
            "original_planner_blob": planner_blob,
            "previous_head": transaction["previous_head"],
            "registry_commit": transaction["commit"],
            "new_blob": after_blob,
            "collector_worker": os.environ["GITHUB_SHA"],
            "collector_run": int(os.environ["GITHUB_RUN_ID"]),
        }),
    }


def observe_provider():
    prefix = WORKER + "/publication/recovery-" + os.environ["GITHUB_RUN_ID"] + "/"
    paths = [
        "reductions/Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2.lean",
        *["proofs/Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2.H" + str(i) + ".lean"
          for i in range(1, 5)],
    ]
    requests = {
        "w241-w141": "https://www.lefttosolve.com/api/submissions/fe43ccb89e449221d4f9f600",
        "w402": "https://www.lefttosolve.com/api/submissions/80668e03486b44d69ca1bee1",
        "w843-queue": "https://www.lefttosolve.com/api/queue?" + urlencode({
            "view": "earliest", "paths": ",".join(paths),
        }),
        "w843-pending": "https://www.lefttosolve.com/api/pending?" + urlencode({
            "view": "earliest", "by": "no-author-", "paths": ",".join(paths),
        }),
    }
    additions = {}
    observations = {}
    for name, url in requests.items():
        observed = dt.datetime.now(dt.timezone.utc).isoformat()
        record = {"url": url, "observed_at": observed}
        try:
            request = Request(url, headers={"User-Agent": "Math Fleet exact receipt recovery"})
            with urlopen(request, timeout=35) as response:
                raw = response.read()
                record["http_status"] = response.status
            additions[prefix + name + ".raw"] = raw
            record.update(bytes=len(raw), sha256=sha256(raw))
            try:
                json.loads(raw)
                record["json"] = True
            except (ValueError, UnicodeError):
                record["json"] = False
        except HTTPError as error:
            raw = error.read()
            additions[prefix + name + ".raw"] = raw
            record.update(http_status=error.code, bytes=len(raw), sha256=sha256(raw))
        except Exception as error:
            record["error"] = type(error).__name__ + ": " + str(error)
        observations[name] = record
    additions[prefix + "observations.json"] = encode(observations)
    return additions


def main():
    RESULT.mkdir(exist_ok=True)
    manifest_raw = (HARNESS / "verification/census-47718359732/parts.json").read_bytes()
    if git_blob(manifest_raw) != "18b87b179f578ee28674936795fd1d71db7a6c4b":
        raise ValueError("original census reconstruction manifest differs")
    manifest = json.loads(manifest_raw)
    packet = Path(os.environ["RUNNER_TEMP"]) / "w843-original-census.zip"
    request = Request(
        "https://nightly.link/tharunekam/math-work/actions/artifacts/16029972520.zip",
        headers={"User-Agent": "W843 original census preservation"},
    )
    with urlopen(request, timeout=90) as response, packet.open("wb") as stream:
        while block := response.read(1 << 20):
            stream.write(block)
    raw = packet.read_bytes()
    if len(raw) != manifest["bytes"] or sha256(raw) != manifest["sha256"]:
        raise ValueError("original census ZIP identity differs")
    with ZipFile(packet) as zipped:
        if zipped.testzip() is not None or len(zipped.infolist()) != 9:
            raise ValueError("original census ZIP inventory or CRC differs")
    additions = {}
    offset = 0
    for part in manifest["parts"]:
        chunk = raw[offset:offset + part["bytes"]]
        offset += part["bytes"]
        if sha256(chunk) != part["sha256"] or git_blob(chunk) != part["git_blob"]:
            raise ValueError("original census chunk differs")
        additions[CENSUS + "/" + part["path"]] = chunk
    if offset != len(raw):
        raise ValueError("original census chunk lengths differ")
    additions[CENSUS + "/archive-progress.json"] = encode({
        "status": "FIFTEEN_VERIFIED_ORIGINAL_CHUNKS_DURABLE",
        "original_sha256": manifest["sha256"],
        "durable_parts": [part["path"] for part in manifest["parts"]],
        "remaining_parts": [],
        "artifact": 16029972520,
        "coverage_result": "INCOMPLETE_ROSTER_COUNT_RECONCILIATION",
        "collector_worker": os.environ["GITHUB_SHA"],
        "collector_run": int(os.environ["GITHUB_RUN_ID"]),
    })
    additions.update(original_heartbeat())
    additions.update(observe_provider())
    git("config", "user.name", "Math Fleet")
    git("config", "user.email", "math-fleet@users.noreply.github.com")
    for attempt in range(6):
        git("fetch", "--quiet", "--no-tags", "--depth=1", "origin", "refs/heads/" + BRANCH)
        baseline = git("rev-parse", "FETCH_HEAD")
        git("checkout", "--quiet", "--detach", baseline)
        changed = []
        for name, content in additions.items():
            path = WORK / name
            if path.is_file() and path.read_bytes() == content:
                continue
            if name.startswith(CENSUS + "/original.zip.part") and path.is_file():
                raise ValueError("durable original census chunk differs")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(content)
            changed.append(name)
        if not changed:
            committed = baseline
            break
        git("add", "--sparse", "--", *changed)
        if sorted(git("diff", "--cached", "--name-only").splitlines()) != sorted(changed):
            raise ValueError("the staged files exceed the verified recovery")
        git(
            "commit", "--quiet", "-m",
            "Erdos687: finish original census preservation and independently replay the official heartbeat",
        )
        committed = git("rev-parse", "HEAD")
        pushed = git("push", "--porcelain", "origin", "HEAD:refs/heads/" + BRANCH, check=False)
        if pushed.returncode == 0:
            break
        if not any(word in pushed.stderr.lower() for word in
                   ("fetch first", "non-fast-forward", "stale", "rejected")):
            raise RuntimeError(pushed.stderr[:800])
    else:
        raise RuntimeError("the worker advanced during all six guarded retries")
    git("fetch", "--quiet", "--no-tags", "--depth=1", "origin", "refs/heads/" + BRANCH)
    for part in manifest["parts"]:
        actual = git("rev-parse", "FETCH_HEAD:" + CENSUS + "/" + part["path"])
        if actual != part["git_blob"]:
            raise ValueError("durable original census readback differs")
    result = {
        "commit": committed, "readback": git("rev-parse", "FETCH_HEAD"),
        "original_archive_sha256": manifest["sha256"], "original_chunks": 15,
        "original_python_replay": "byte-identical",
        "coverage_result": "INCOMPLETE_ROSTER_COUNT_RECONCILIATION",
    }
    (RESULT / "recovery.json").write_bytes(encode(result))
    print(json.dumps(result))


if __name__ == "__main__":
    main()
