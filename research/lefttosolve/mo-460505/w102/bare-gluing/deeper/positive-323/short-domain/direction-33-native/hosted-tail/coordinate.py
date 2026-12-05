"""Publish append-only, independently replayed results for the signed-33 reserved tail."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

BRANCH = "research/math-fleet/w102"
HOME_PATH = "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain"
TAIL = HOME_PATH + "/direction-33-native/hosted-tail"
REQUEST_PATH = TAIL + "/requests/first-census.json"


def git(*args, data=None, env=None, check=True):
    return subprocess.run(["git", *args], input=data, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, env=env, check=check)


def head():
    git("fetch", "--no-tags", "--depth=1", "origin", "refs/heads/" + BRANCH)
    return git("rev-parse", "FETCH_HEAD").stdout.decode().strip()


def git_file(commit, path):
    found = git("ls-tree", commit, "--", path).stdout
    if not found:
        return None
    return git("show", f"{commit}:{path}").stdout


def root_path(index):
    return f"{TAIL}/records/1664-{index:03d}.json"


def check_existing(raw, index, request, request_digest):
    item = json.loads(raw)
    expected = (request["science_commit"], request_digest, 323, [1297, 33], 1664, index)
    result = item["result"]
    identity = (item["science_commit"], item["request_sha256"], result["sample"],
                result.get("condition", result.get("conditional_on")),
                result["primary_template"], result["native_index"])
    if identity != expected or result["status"] not in {"bounded", "excluded"}:
        raise ValueError(f"unrecognized checkpoint for native case {index}")
    if result["status"] == "excluded":
        if not result.get("certificate") or not result.get("replay"):
            raise ValueError("positive proof missing")
    elif not (result.get("examined") or result.get("candidate_equality_conflict")):
        raise ValueError("bounded result has no scientific evidence")


def publish(index, raw, request, digest, fixed_request):
    check_existing(raw, index, request, digest)
    path = root_path(index)
    blob = git("hash-object", "-w", "--stdin", data=raw).stdout.decode().strip()
    for _ in range(15):
        parent = head()
        if git_file(parent, REQUEST_PATH) != fixed_request:
            raise ValueError("request has changed on the worker ref")
        existing = git_file(parent, path)
        if existing is not None:
            if existing != raw:
                raise ValueError(f"checkpoint changed at {path}")
            return parent
        duplicate = HOME_PATH + f"/direction-33-native/continuations/1664-{index:03d}.json"
        if git_file(parent, duplicate) is not None:
            raise ValueError(f"another lane already published {duplicate}")
        with tempfile.TemporaryDirectory() as tmp:
            env = dict(os.environ, GIT_INDEX_FILE=str(Path(tmp) / "index"))
            git("read-tree", parent, env=env)
            git("update-index", "--add", "--cacheinfo", f"100644,{blob},{path}", env=env)
            tree = git("write-tree", env=env).stdout.decode().strip()
        verdict = json.loads(raw)["result"]["status"]
        subject = f"mo-460505: record verified signed-33 native 1664/{index} result {verdict}"
        commit = git("commit-tree", tree, "-p", parent, "-m", subject).stdout.decode().strip()
        changed = git("diff-tree", "--no-commit-id", "--name-only", "-r", parent, commit).stdout.decode().splitlines()
        if changed != [path]:
            raise ValueError("unexpected files in checkpoint")
        push = git("push", "origin", f"{commit}:refs/heads/{BRANCH}", check=False)
        if push.returncode == 0:
            if git_file(head(), path) != raw:
                raise ValueError("remote readback mismatch")
            return commit
        if head() == parent:
            raise RuntimeError(push.stderr.decode())
    raise RuntimeError("worker branch remained busy after 15 fast-forward retries")


def main(science_path, work_path):
    science, work = Path(science_path).resolve(), Path(work_path).resolve()
    work.mkdir(parents=True, exist_ok=True)
    fixed_request = Path(REQUEST_PATH).read_bytes()
    digest = hashlib.sha256(fixed_request).hexdigest()
    request = json.loads(fixed_request)
    if digest != os.environ["REQUEST_SHA"] or request["science_commit"] != os.environ["SCIENCE_SHA"]:
        raise ValueError("unknown request or source")
    if os.environ.get("GITHUB_REF") != "refs/heads/" + BRANCH:
        raise ValueError("incorrect working branch")
    if subprocess.check_output(["git", "-C", str(science), "rev-parse", "HEAD"]).decode().strip() != request["science_commit"]:
        raise ValueError("unexpected scientific checkout")
    reserve_path = science / TAIL / "reservation.json"
    if hashlib.sha256(reserve_path.read_bytes()).hexdigest() != request["reservation_sha256"]:
        raise ValueError("reservation changed")
    reserve = json.loads(reserve_path.read_bytes())
    indices = reserve["original_root_indices"]
    if len(indices) != 64 or len(set(indices)) != 64 or reserve["primary_template"] != 1664:
        raise ValueError("incorrect 64-case region")
    current = head()
    if git_file(current, REQUEST_PATH) != fixed_request:
        raise ValueError("superseded operation")
    pending = []
    for i in indices:
        prior = git_file(current, root_path(i))
        if prior is not None:
            check_existing(prior, i, request, digest)
        else:
            alternate = HOME_PATH + f"/direction-33-native/continuations/1664-{i:03d}.json"
            if git_file(current, alternate) is not None:
                raise ValueError("claimed case belongs to another lane")
            pending.append(i)
    if not pending:
        print("All 64 individual results already exist")
        return
    unit = science / HOME_PATH
    inputs, results = work / "inputs", work / "results"
    pending_path = work / "pending.json"
    pending_path.write_text(json.dumps(pending))
    deadline = int(time.time()) + 72 * 60
    subprocess.run(["node", str(unit / "reconstruct-1996-incidence-input.mjs"), str(inputs)], check=True)
    command = ["node", str(science / TAIL / "screen-tail.mjs"), str(inputs),
               str(pending_path), str(results), str(reserve_path), str(deadline)]
    received = []
    with subprocess.Popen(command, stdout=subprocess.PIPE, text=True) as worker:
        for line in worker.stdout:
            event = json.loads(line)
            i = event["index"]
            if len(received) >= len(pending) or i != pending[len(received)]:
                raise ValueError("out-of-order or unexpected root")
            result = json.loads((results / f"{i}.json").read_bytes())
            item = {"science_commit": request["science_commit"], "request_sha256": digest, "result": result}
            raw = (json.dumps(item, separators=(",", ":")) + "\n").encode()
            pin = publish(i, raw, request, digest, fixed_request)
            received.append(i)
            print(json.dumps({"native_index": i, "status": result["status"], "commit": pin}), flush=True)
        if worker.wait():
            raise RuntimeError("mathematical worker did not complete cleanly")
    if not received:
        raise RuntimeError("no substantive result before time budget")
    print(json.dumps({"published": len(received), "remaining": len(pending) - len(received)}))


if __name__ == "__main__":
    main(*sys.argv[1:])
