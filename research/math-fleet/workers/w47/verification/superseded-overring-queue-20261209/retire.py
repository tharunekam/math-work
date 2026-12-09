"""Retire this worker's exact reviewed queued runs after validating replacements."""
import json
import os
import time
from datetime import datetime, timezone
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import Request, urlopen

plan = json.loads(Path(os.environ["PLAN_FILE"]).read_bytes())
base = "https://api.github.com/repos/" + plan["repository"]
headers = {"Authorization": "Bearer " + os.environ["GH_TOKEN"], "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28"}
records = []


def request(path, method="GET"):
    with urlopen(Request(base + path, headers=headers, method=method), timeout=30) as res:
        raw = res.read()
        return res.status, json.loads(raw) if raw else None


def verified(row):
    _, data = request("/actions/runs/" + str(row["run_id"]))
    assert all(data[key] == row[key] for key in ("head_sha", "head_branch", "path")), row
    assert data["id"] == row["run_id"]
    return data


for row in plan["candidates"]:
    assert row["run_id"] not in plan["preserve"] and row["head_branch"].startswith("verification/w47-")
    record = {"run_id":row["run_id"], "utc":datetime.now(timezone.utc).isoformat(), "reason":row["reason"]}
    try:
        current = verified(row)
        record["prior_state"] = current["status"]
        if current["status"] != "queued":
            record["outcome"] = "preserved-active-or-completed"
        else:
            replacements = [verified(r) for r in row["replacements"]]
            safe = all(r["status"] in ("queued", "in_progress") or r["conclusion"] == "success" for r in replacements)
            record["replacement_states"] = [{key:r[key] for key in ("id","status","conclusion")} for r in replacements]
            if not safe:
                record["outcome"] = "preserved-replacement-needs-attention"
            elif verified(row)["status"] != "queued":
                record["outcome"] = "preserved-started-during-check"
            else:
                status, _ = request("/actions/runs/" + str(row["run_id"]) + "/cancel", "POST")
                record["cancel_http_status"] = status
                record["outcome"] = "cancellation-requested"
                for attempt in range(6):
                    observed = verified(row)
                    record["final_status"] = observed["status"]
                    record["final_conclusion"] = observed["conclusion"]
                    if observed["status"] == "completed":
                        break
                    time.sleep(2)
                if record.get("final_conclusion") == "cancelled":
                    record["outcome"] = "cancelled-superseded-queued-run"
    except HTTPError as error:
        record["outcome"] = "api-failure"
        record["http_status"] = error.code
        record["error"] = error.read().decode("utf-8", errors="replace")[:700]
    except Exception as error:
        record["outcome"] = "preflight-failure"
        record["error"] = str(error)
    records.append(record)
    print("OWN_QUEUE_RETIREMENT " + json.dumps(record, separators=(",", ":")), flush=True)
Path("retirement-results.json").write_text(json.dumps({"review":plan["reviewed_at"],"results":records}, indent=2)+"\n")
