"""Prepare or apply one W93 registry action in a checkout of tharunekam/math-work."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import urllib.request

PROBLEM = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H3"
RUN = "w93-c9e7-signotope-h3"
CONTROL = "research/agent-operations/CONTROL.json"
LEGACY = "research/math-fleet/CONTROL.json"
PATH = "proofs/" + PROBLEM + ".lean"
REGISTRY = "agent-operations"
JOURNAL = "math-fleet-control"


def git(*args, data=None, env=None):
    return subprocess.check_output(["git", *args], input=data, env=env)


def ref(branch):
    return "refs/heads/" + branch


def fetch(branch):
    tip = "refs/w93-delivery/" + str(os.getpid()) + "/" + branch
    git("fetch", "--quiet", "--no-tags", "--depth=1", "origin", "+" + ref(branch) + ":" + tip)
    return git("rev-parse", tip).decode().strip()


def blob(commit, path):
    spec = commit + ":" + path
    return git("rev-parse", spec).decode().strip(), git("show", spec)


def pin(locator):
    commit, sep, path = locator.partition(":")
    if not sep or not re.fullmatch(r"[0-9a-f]{40}", commit) or not path:
        raise ValueError("Specify the full math-work commit and path as SHA:path")
    git("fetch", "--quiet", "--no-tags", "--depth=1", "origin", commit)
    return {"commit": commit, "path": path}, blob(commit, path)[1]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("op", choices=["claim", "ready", "submit", "complete"])
    p.add_argument("--generation", type=int)
    p.add_argument("--checkpoint", help="immutable math-work SHA:path")
    p.add_argument("--proof", help="exact verified Lean file as math-work SHA:path")
    p.add_argument("--sha256", help="digest in the official verification evidence")
    p.add_argument("--url", help="observed signed receipt or upstream pull request")
    p.add_argument("--merge", help="canonical upstream merge SHA")
    p.add_argument("--apply", action="store_true", help="commit and fast-forward the registry")
    args = p.parse_args()
    remote = git("remote", "get-url", "origin").decode().strip()
    if not re.search(r"(?:/|:)tharunekam/math-work(?:\.git)?/?$", remote):
        p.error("The origin must be tharunekam/math-work")
    if args.op != "claim" and args.generation is None:
        p.error("Use the currently held generation")
    now = datetime.datetime.now(datetime.timezone.utc).isoformat()
    action = {"op": args.op, "track": "lefttosolve", "task": PROBLEM, "run_id": RUN, "now": now}
    if args.generation is not None:
        action["generation"] = args.generation
    if args.checkpoint:
        action["checkpoint"], _ = pin(args.checkpoint)
    if args.op == "ready" and not args.checkpoint:
        p.error("Use the immutable verification or proof checkpoint")
    if args.op in {"ready", "complete"}:
        if not args.proof or not re.fullmatch(r"[0-9a-f]{64}", args.sha256 or ""):
            p.error("Supply the checked file and the independently recorded SHA-256")
        location, proof = pin(args.proof)
        if location["path"].split("/")[-1] != PATH.split("/")[-1]:
            p.error("The checked filename must match the exact target")
        if hashlib.sha256(proof).hexdigest() != args.sha256:
            p.error("The verification digest differs from the immutable file")
        action["proof_sha256"] = args.sha256
    if args.op == "submit":
        action["url"] = args.url
    if args.op == "complete":
        if not re.fullmatch(r"[0-9a-f]{40}", args.merge or ""):
            p.error("Supply the independently observed canonical merge")
        url = "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/" + args.merge + "/" + PATH
        with urllib.request.urlopen(url, timeout=40) as response:
            upstream = response.read()
        if upstream != proof:
            p.error("The canonical file differs from the checked proof")
        action["merge_commit"] = args.merge
        action["url"] = "https://github.com/lefttosolve2/open-math-agents/commit/" + args.merge
    head, legacy_head = fetch(REGISTRY), fetch(JOURNAL)
    old_blob, state = blob(head, CONTROL)
    legacy_blob, old_legacy = blob(legacy_head, LEGACY)
    key = "lefttosolve:" + PROBLEM
    before = json.loads(state)["tasks"]
    if args.op == "claim" and before[key]["phase"] not in {"ready", "submitted"}:
        p.error("The delivery follow-up claim requires a ready or submitted entry")
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        (d / "planner.py").write_bytes(blob(head, "tools/agent_claims.py")[1])
        (d / "state").write_bytes(state)
        (d / "legacy").write_bytes(old_legacy)
        (d / "action").write_text(json.dumps(action))
        plan = json.loads(subprocess.check_output([
            "python3", str(d / "planner.py"), "--state", str(d / "state"),
            "--action", str(d / "action"), "--head", head, "--blob", old_blob,
            "--legacy-state", str(d / "legacy"), "--legacy-head", legacy_head,
            "--legacy-blob", legacy_blob,
        ]))
        if not plan["changed"]:
            print(json.dumps({k: plan.get(k) for k in ("status", "run_id", "generation", "phase", "expected_head")}, indent=2))
            return
        if plan["status"] != args.op or plan["expected_head"] != head:
            raise RuntimeError("The planner returned a different operation")
        data = plan["content"].encode()
        after = json.loads(data)["tasks"]
        if set(before) != set(after) or any(v != after[k] for k, v in before.items() if k != key):
            raise RuntimeError("The proposal affects another task")
        report = {"action": args.op, "prior_head": head, "new_blob": plan["new_blob"], "task": after[key]}
        if args.apply:
            if fetch(JOURNAL) != legacy_head:
                raise RuntimeError("Legacy snapshot changed. Run the planner again")
            new_blob = git("hash-object", "-w", "--stdin", data=data).decode().strip()
            if new_blob != plan["new_blob"]:
                raise RuntimeError("The proposed Git blob does not match")
            env = dict(os.environ, GIT_INDEX_FILE=str(d / "index"))
            git("read-tree", head, env=env)
            git("update-index", "--cacheinfo", "100644," + new_blob + "," + CONTROL, env=env)
            tree = git("write-tree", env=env).decode().strip()
            commit = git("commit-tree", tree, "-p", head, "-m", args.op.capitalize() + " W93 Erdos 107 H3 delivery").decode().strip()
            git("push", "--quiet", "origin", commit + ":" + ref(REGISTRY))
            receipt = fetch(REGISTRY)
            actual = json.loads(blob(receipt, CONTROL)[1])["tasks"][key]
            if actual != after[key]:
                raise RuntimeError("The W93 record changed on readback. Inspect the registry")
            report.update(committed=commit, observed=receipt)
        print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
