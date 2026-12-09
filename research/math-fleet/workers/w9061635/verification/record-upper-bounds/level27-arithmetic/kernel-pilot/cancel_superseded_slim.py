"""Cancel only this worker's exactly audited and still-queued obsolete native runs."""
from pathlib import Path
import json
import os
import urllib.error
import urllib.request

ROOT = Path.cwd()
manifest = ROOT / "harness" / "research/math-fleet/workers/w9061635/verification/record-upper-bounds/level27-arithmetic/kernel-pilot/slim-cancellation-manifest.json"
plan = json.loads(manifest.read_text(encoding="utf-8"))
protected = set(plan["protected"])
base = "https://api.github.com/repos/tharunekam/math-work/actions/runs/"
token = os.environ["GH_TOKEN"]
result = {"manifest": manifest.as_posix(), "worker": plan["worker"], "actions": []}
output = ROOT / "results" / "queued-run-consolidation.json"
output.parent.mkdir(exist_ok=True)

def request(url, method="GET"):
    req = urllib.request.Request(url, data=b"" if method == "POST" else None, method=method,
        headers={"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "w9061635-native-repair"})
    try:
        with urllib.request.urlopen(req, timeout=30) as response:
            return response.status, response.read().decode("utf-8", errors="replace")
    except urllib.error.HTTPError as error:
        return error.code, error.read().decode("utf-8", errors="replace")

for item in plan["superseded"]:
    run_id = item["run_id"]
    if run_id in protected or item["branch"] != "research/math-fleet/w9061635":
        raise ValueError("Cancellation manifest intersects a protected or foreign run")
    row = {"run_id": run_id, "expected_head": item["head_sha"], "action": "preserved"}
    try:
        code, raw = request(base + str(run_id))
        row["read_status"], row["read_body"] = code, raw
        if code == 200:
            current = json.loads(raw)
            exact = (current["status"] == "queued"
                     and current["head_branch"] == item["branch"]
                     and current["head_sha"] == item["head_sha"]
                     and current["path"].split("@")[0] == item["path"])
            if exact:
                status, body = request(base + str(run_id) + "/cancel", "POST")
                row["cancel_status"], row["cancel_body"] = status, body
                row["action"] = "cancellation_requested" if status == 202 else "request_rejected"
    except Exception as error:
        row["error"] = type(error).__name__ + " " + str(error)
    result["actions"].append(row)
    output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({key: value for key, value in row.items() if key.endswith("body") is False}),
          flush=True)
