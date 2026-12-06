"""Resume disjoint sample-323 six-flat prefix trees, using a W102-only append-only chain."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

BRANCH = "research/math-fleet/w102"
STUDY = Path("research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39")
WORK_AREA = STUDY / "sixflat-work"
FROZEN = STUDY / "sixflat-314-first-combined-signed-frontier.json"


def call(args, *, cwd=None, capture=False, check=True):
    return subprocess.run(args, cwd=cwd, check=check, stdout=subprocess.PIPE if capture else None)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git(*args, cwd=None, check=True):
    return call(["git", *args], cwd=cwd, capture=True, check=check)


def blob(commit, path, cwd=None):
    if not git("ls-tree", "-z", "--name-only", commit, "--", str(path), cwd=cwd).stdout:
        return None
    return git("show", f"{commit}:{path}", cwd=cwd).stdout


def refresh(pub):
    git("fetch", "--quiet", "origin", f"refs/heads/{BRANCH}", cwd=pub)
    tip = git("rev-parse", "FETCH_HEAD", cwd=pub).stdout.decode().strip()
    git("reset", "--quiet", "--hard", tip, cwd=pub)
    return tip


def publish(pub, path, contents, total, rec):
    for attempt in range(9):
        tip = refresh(pub)
        prior = blob(tip, path, cwd=pub)
        if prior is not None:
            if prior != contents:
                raise RuntimeError(f"Conflicting receipt at {path}")
            return
        target = pub / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(contents)
        git("add", "--", str(path), cwd=pub)
        git("commit", "-q", "-m", f"mo-460505 W102 D314={total} wave {rec['wave']} checks {len(rec['nodes'])} nodes; {len(rec['pending'])} remain", cwd=pub)
        result = git("push", "origin", f"HEAD:refs/heads/{BRANCH}", cwd=pub, check=False)
        if not result.returncode:
            return
        time.sleep(attempt + 1)
    raise RuntimeError(f"Could not append {path} with a current W102 lease")


def witnessed_tail(root, initial, expected):
    """Identify the exact pinned tail and verify every durable successor in this run."""
    prior = initial
    inside = json.loads(prior)
    count = 0
    while inside["wave"] < expected["wave"]:
        digest = sha(prior)
        path = WORK_AREA / "checkpoints" / str(root) / (digest + ".json")
        after = path.read_bytes()
        q = json.loads(after)
        if (q["previous_sha256"] != digest or q["root_total"] != root
                or q["initial_pending"] != inside["pending"] or q["wave"] != inside["wave"] + 1
                or not q["nodes"]):
            raise RuntimeError(f"Invalid saved tree at {path}")
        if any(n.get("end") and n["end"][0] == "complete-internal-table" for n in q["nodes"]):
            raise RuntimeError(f"Internal table already saved at {path}; census must not label it exhausted")
        count += len(q["nodes"])
        prior, inside = after, q
    if len(inside["pending"]) != expected["pending"] or count != expected["nodes"]:
        raise RuntimeError("Initial six-flat wave differs from the independently read job log")
    return prior

def main():
    if os.environ.get("GITHUB_REPOSITORY") != "tharunekam/math-work" or os.environ.get("GITHUB_REF") != f"refs/heads/{BRANCH}":
        raise RuntimeError("Wrong repository or branch")
    lane = int(sys.argv[1])
    event = os.environ["GITHUB_SHA"]
    request_dir = str(WORK_AREA / "requests") + "/"
    edited = git("diff-tree", "--no-commit-id", "--name-only", "-r", event).stdout.decode().splitlines()
    requests = [name for name in edited if name.startswith(request_dir) and name.endswith(".json")]
    if len(requests) != 1:
        raise RuntimeError("Exactly one new scientific request must be named")
    req = json.loads(Path(requests[0]).read_text())
    if req["schema"] not in (1, 2) or req["lanes"] != 4 or not 0 <= lane < 4 or not 1 <= req["budget"] <= 1024 or not 1 <= req["waves"] <= 8:
        raise RuntimeError("Invalid research limits")
    frozen = FROZEN.read_bytes()
    if sha(frozen) != req["frontier_sha256"]:
        raise RuntimeError("Frozen frontier differs")
    roots = sorted((r for r in json.loads(frozen)["root_states"] if r["pending"]), key=lambda r: r["t"])
    if [r["t"] for r in roots] != req["roots"] or len(roots) != 36:
        raise RuntimeError("Root scope mismatch")
    if req["schema"] == 2:
        if req["previous_run"] != 47588548329 or set(req["previous"]) != {str(r["t"]) for r in roots}:
            raise RuntimeError("Expected exactly the 36 roots of the completed earlier calculation")
        if sum(v["nodes"] for v in req["previous"].values()) != 68705 or sum(v["pending"] for v in req["previous"].values()) != 381:
            raise RuntimeError("Prior complete census mismatch")
    repo = Path.cwd()
    with tempfile.TemporaryDirectory() as td:
        parent = Path(td)
        pub = parent / "publisher"
        git("worktree", "add", "--quiet", "--detach", str(pub), event)
        try:
            git("config", "user.name", "github-actions[bot]", cwd=pub)
            git("config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com", cwd=pub)
            for r in roots[lane::4]:
                total = r["t"]
                prior = (STUDY / r["path"]).read_bytes()
                if sha(prior) != r["src_sha256"]:
                    raise RuntimeError(f"Incorrect frozen D314={total} predecessor")
                if req["schema"] == 2:
                    prior = witnessed_tail(total, prior, req["previous"][str(total)])
                until = json.loads(prior)["wave"] + req["waves"]
                while True:
                    old = json.loads(prior)
                    if not old["pending"] or old["wave"] >= until or any(n.get("end", [None])[0] == "complete-internal-table" for n in old.get("nodes", []) if n.get("end")):
                        break
                    previous_digest = sha(prior)
                    path = WORK_AREA / "checkpoints" / str(total) / (previous_digest + ".json")
                    tip = refresh(pub)
                    existing = blob(tip, path, cwd=pub)
                    if existing is None:
                        source = parent / "predecessor.json"
                        output = parent / "result.json"
                        source.write_bytes(prior)
                        args = ["node",str(STUDY / "resume-sixflat-with-global-clauses.mjs"),str(STUDY),str(source),str(req["budget"]),str(output)]
                        if req["schema"] == 2:
                            args.append("signed-636174")
                        call(args,cwd=repo)
                        existing = output.read_bytes()
                    nxt = json.loads(existing)
                    if (nxt["previous_sha256"] != previous_digest or nxt["wave"] != old["wave"] + 1 or nxt["root_total"] != total or nxt["initial_pending"] != old["pending"] or not nxt["nodes"]):
                        raise RuntimeError(f"Invalid mathematical successor {path}")
                    if blob(tip, path, cwd=pub) is None:
                        publish(pub, path, existing, total, nxt)
                    print(f"root={total} wave={nxt['wave']} nodes={len(nxt['nodes'])} remaining={len(nxt['pending'])}",flush=True)
                    prior = existing
        finally:
            git("worktree", "remove", "--force", str(pub), check=False)


if __name__ == "__main__":
    main()
