"""Durable module receipts and dependency-aware continuous checker wakeups."""
import base64
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path.cwd()
WORK = ROOT / "work"
BRANCH = "research/math-fleet/w249"
WORKER = "research/math-fleet/workers/w249"
LEMMAS = WORKER + "/lemmas/"
REF = "refs/remotes/origin/" + BRANCH
REPO = "tharunekam/math-work"


def git(*args):
    return subprocess.check_output(["git", "-C", str(WORK), *args])


def publish(round_number):
    folder = ROOT / "rounds" / str(round_number)
    status = json.loads((folder / "status.json").read_text())
    source, tree = (folder / "revision.txt").read_text().splitlines()
    logs = {p.name: p.read_text() for p in sorted(folder.glob("*.log"))}
    result = (folder / "result.txt").read_text().strip()
    if not status or result not in {"passed", "failed"}:
        raise ValueError("Missing completed module replay")
    if not all(re.fullmatch("[0-9a-f]{40}", sha) for sha in (source, tree)):
        raise ValueError("Missing immutable worker source")
    original = {p.name: p.read_text() for p in sorted((ROOT / "results").iterdir()) if p.is_file()}
    receipt = {"workflow_commit": os.environ["GITHUB_SHA"], "run": int(os.environ["GITHUB_RUN_ID"]),
               "round": round_number, "source": source, "tree": tree, "result": result,
               "kernel_setup": original, "modules": status, "logs": logs}
    data = (json.dumps(receipt, ensure_ascii=False, indent=2) + "\n").encode()
    path = f"{WORKER}/checks/kernel/{receipt['run']}/round-{round_number}.json"
    payload = {"branch": BRANCH, "message": f"W249 MO270482: archive kernel revision {round_number} ({result}) at {source[:12]}",
               "content": base64.b64encode(data).decode()}
    for _ in range(12):
        sent = subprocess.run(["gh","api","--method","PUT",f"repos/{REPO}/contents/{path}","--input","-"],
                              input=json.dumps(payload).encode(), capture_output=True)
        if sent.returncode == 0:
            print(json.loads(sent.stdout)["commit"]["sha"], flush=True)
            return
        existing = subprocess.run(["gh","api",f"repos/{REPO}/contents/{path}?ref={BRANCH}"],
                                  capture_output=True)
        if existing.returncode == 0:
            result_sha = json.loads(existing.stdout)["sha"]
            expected = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
            if expected != result_sha:
                raise RuntimeError("Existing immutable round receipt conflicts")
            return
        print(sent.stderr.decode(errors="replace")[:300], flush=True)
        time.sleep(5)
    raise RuntimeError("Could not save this immutable checker receipt")


def git_refs():
    git("fetch","--quiet","--depth=1","origin","+refs/heads/"+BRANCH+":"+REF)
    return {Path(name).stem: sha for line in git("ls-tree","-r",REF,"--",LEMMAS).decode().splitlines()
            for meta,name in [line.split("\t",1)] for sha in [meta.split()[-1]] if name.endswith(".lean")}


def wait_for_repair(round_number):
    folder = ROOT / "rounds" / str(round_number)
    status = json.loads((folder / "status.json").read_text())
    revision = (folder / "revision.txt").read_text().splitlines()[0]
    failed = {n for n, entry in status.items() if entry["result"] == "failed"}
    if not failed:
        raise ValueError("No independent failing module found")
    pending = list(failed)
    tracked = set()
    while pending:
        name = pending.pop()
        if name in tracked:
            continue
        tracked.add(name)
        text = git("show", f"{revision}:{LEMMAS}{name}.lean").decode()
        imports = re.findall(r"^(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.]+)", text, re.M)
        pending.extend(n for n in imports if n in status and n not in tracked)
    print("Waiting for edits to failed modules or their imports:", sorted(failed), flush=True)
    for _ in range(120):
        try:
            current = git_refs()
        except subprocess.CalledProcessError:
            time.sleep(10)
            continue
        changed = sorted(n for n in tracked if status[n]["git_blob"] != current.get(n))
        if changed:
            print("A repair revision is available:", changed, flush=True)
            with open(os.environ["GITHUB_OUTPUT"], "a") as out:
                print("changed=true",file=out)
            return
        time.sleep(10)
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        print("changed=false",file=out)


if __name__ == "__main__":
    mode, number = sys.argv[1:]
    if mode == "publish":
        publish(int(number))
    elif mode == "wait":
        wait_for_repair(int(number))
    else:
        raise ValueError(mode)
