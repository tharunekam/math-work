"""Transfer an untouched queued read-only census to an available runner."""
import concurrent.futures
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import urllib.request
from datetime import datetime, timezone

HERE = Path(__file__).resolve().parent
REPO = "tharunekam/math-work"
LEGACY = {
    48135255258: ("088b9fae115e8a6b54f738c90c0536dac7c7c819", ["workers", "submission", "original"]),
    48138362507: ("bd378d75170fc61e4a8e9f452f6ce3ec021b8765", []),
    48140890612: ("6b928f1fe288337373e1ee3871b8ac554b8ab854", ["adopter"]),
}
OWNERS = {"submission":"tharunekam", "original":"parker-spec", "adopter":"wqty123"}

def request(path, method="GET"):
    req = urllib.request.Request("https://api.github.com/repos/" + REPO + path,
        method=method, headers={"Accept":"application/vnd.github+json",
            "Authorization":"Bearer " + os.environ["GH_TOKEN"], "User-Agent":"fin13-queue-recovery"})
    with urllib.request.urlopen(req, timeout=35) as response:
        body = response.read()
        return json.loads(body) if body.strip() else {}

def transfer(run, expected_head, scopes):
    info = request("/actions/runs/" + str(run))
    if info["head_sha"] != expected_head:
        raise RuntimeError("unexpected original head")
    outcome = info.get("conclusion")
    if outcome in ("failure","timed_out","cancelled"):
        print("RECOVER_TERMINAL", run, outcome, scopes, flush=True)
        return scopes
    if outcome:
        print("PRESERVE_COMPLETED", run, outcome, flush=True)
        return []
    jobs = request("/actions/runs/" + str(run) + "/jobs?per_page=100")["jobs"]
    states = [j["status"] for j in jobs]
    if not states or any(state != "queued" for state in states):
        print("PRESERVE_ACTIVE", run, states, flush=True)
        return []
    request("/actions/runs/" + str(run) + "/cancel", "POST")
    print("TRANSFERRED_FROM_QUEUE", run, expected_head, states, scopes, flush=True)
    return scopes

def read_scope(scope):
    dest = Path("result") / scope
    dest.mkdir(parents=True, exist_ok=True)
    command = [sys.executable,"-I",str(Path(__file__).resolve()),"inspect",scope]
    subprocess.run(command, cwd=dest, check=True)
    return scope

if __name__ == "__main__" and sys.argv[1:] and sys.argv[1] == "inspect":
    scope = sys.argv[2]
    module = runpy.run_path(str(HERE / "physical.py"))
    if scope == "workers":
        module["worker"]()
    else:
        inspect = module["recover_tree_paths"]
        inspect.__globals__["OWNER"] = OWNERS[scope]
        inspect()
elif __name__ == "__main__":
    selected = []
    for run, (head, modes) in LEGACY.items():
        try:
            selected.extend(transfer(run,head,modes))
        except Exception as error:
            print("KEPT_ORIGINAL",run,type(error).__name__,str(error),flush=True)
    Path("result").mkdir(exist_ok=True)
    Path("result/transfer.json").write_text(json.dumps({"at":datetime.now(timezone.utc).isoformat(),
        "runner":os.environ.get("RUNNER_NAME"),"selected":selected},indent=2))
    print("SELECTED",selected,flush=True)
    with concurrent.futures.ThreadPoolExecutor(2) as pool:
        results = list(pool.map(read_scope,selected))
    print("FINISHED",results,flush=True)
