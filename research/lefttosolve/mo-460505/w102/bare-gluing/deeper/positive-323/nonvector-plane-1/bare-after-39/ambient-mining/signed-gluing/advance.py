"""Execute one of four disjoint lanes of the frozen W102 ambient signed census."""
import hashlib
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import time

BRANCH = "research/math-fleet/w102"
DIR = Path("research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-gluing")
ROOT = Path.cwd().resolve()
DEST = ROOT / DIR
LANES = 4
DOMAIN = "3d88c317b80d886deb1370d0757bdbd97a59034720cf1c52ba3c0282e5372474"
NEGATIVE = "e387b209c14172fdd51309608830b3adf9b3bbdca4c40fe53e82ccc50aa37093"

def git(*args, cwd=ROOT, check=True):
    return subprocess.run(["git", *args], cwd=cwd, check=check, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, text=True)

def update_tip():
    git("fetch", "--no-tags", "--depth=1", "origin", "refs/heads/" + BRANCH)
    return git("rev-parse", "FETCH_HEAD").stdout.strip()

def remote_file(tip, path):
    return git("show", f"{tip}:{path.as_posix()}", check=False)

def verify(path, lo, hi):
    data = json.loads(path.read_text())
    if (data.get("lo"), data.get("hi")) != (lo, hi):
        raise ValueError("wrong checkpoint interval")
    subprocess.run(["node", str(DEST / "verify.mjs"), str(path)], check=True, timeout=300)

def persist(path, result, lo, hi):
    for attempt in range(20):
        tip = update_tip()
        old = remote_file(tip, path)
        if old.returncode == 0:
            if old.stdout.encode() != result.read_bytes():
                raise RuntimeError("conflicting immutable result already occupies " + str(path))
            return
        with tempfile.TemporaryDirectory() as td:
            work = Path(td) / "repo"
            git("worktree", "add", "--quiet", "--detach", str(work), tip)
            try:
                dest = work / path
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(result.read_bytes())
                git("add", "--", str(path), cwd=work)
                staged = git("diff", "--cached", "--name-only", cwd=work).stdout.splitlines()
                if staged != [path.as_posix()]:
                    raise RuntimeError("unexpected publication path")
                git("-c", "user.name=W102 signed census",
                    "-c", "user.email=41898282+github-actions[bot]@users.noreply.github.com",
                    "commit", "-qm", f"mo-460505 W102/323 certify nonzero signed cases [{lo},{hi})", cwd=work)
                pushed = git("push", "origin", "HEAD:refs/heads/" + BRANCH, cwd=work, check=False)
                if pushed.returncode == 0:
                    return
                if not any(s in (pushed.stderr + pushed.stdout) for s in ("fetch first", "non-fast-forward", "stale info", "cannot lock ref", "failed to update ref", "expected")):
                    raise RuntimeError(pushed.stderr)
            finally:
                git("worktree", "remove", "--force", str(work))
        time.sleep(min(13, 1+attempt)+random.random())
    raise RuntimeError("worker ref remained busy after 20 non-force retries")

def main():
    if os.environ.get("GITHUB_REF") != "refs/heads/" + BRANCH:
        raise RuntimeError("invalid worker ref")
    lane = int(sys.argv[1])
    if lane not in range(LANES):
        raise ValueError("invalid matrix lane")
    pin = os.environ["GITHUB_SHA"]
    additions = git("diff-tree", "--no-commit-id", "--name-only", "--diff-filter=A", "-r", pin+"^",pin).stdout.splitlines()
    targets = [Path(z) for z in additions if Path(z).parent == DIR/"requests" and z.endswith(".json")]
    if len(targets) != 1:
        raise ValueError("exactly one new immutable scientific request required")
    request=json.loads(targets[0].read_text())
    if request["domain_sha256"] != DOMAIN or request["mask_sha256"] != NEGATIVE:
        raise ValueError("signed input mismatch")
    for name in ("input-636156.json", "solve.mjs", "verify.mjs", "advance.py"):
        if hashlib.sha256((DEST/name).read_bytes()).hexdigest() != request["source_sha256"][name]:
            raise ValueError("unrecognized counting source: " + name)
    ranges=request["ranges"]
    all_ranges = {(lo,min(lo+100,4615)) for lo in range(100,4615,100)}
    tuples=[tuple(v) for v in ranges]
    if not tuples or len(set(tuples)) != len(tuples) or any(v not in all_ranges for v in tuples):
        raise ValueError("noncanonical, empty, or overlapping range")
    for lo,hi in sorted(tuples):
        if (lo//100-1)%LANES != lane:
            continue
        path=DIR / "checkpoints" / f"{lo}-{hi}.json"
        with tempfile.TemporaryDirectory() as td:
            result=Path(td)/"result.json"
            known=remote_file(update_tip(), path)
            if known.returncode == 0:
                result.write_text(known.stdout)
                verify(result,lo,hi)
                continue
            subprocess.run(["node", str(DEST / "solve.mjs"), str(lo), str(hi), str(result)],check=True, timeout=900)
            verify(result,lo,hi)
            persist(path,result,lo,hi)

if __name__ == "__main__":
    main()
