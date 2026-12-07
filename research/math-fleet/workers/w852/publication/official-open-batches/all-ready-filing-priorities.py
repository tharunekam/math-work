"""Read every public filing-priority row for an immutable publisher registry."""
import datetime as dt
import hashlib
import json
from pathlib import Path
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

ROOT = "https://lefttosolve.com"

def public_json(route, params=None):
    url = ROOT + route
    if params:
        url += "?" + urllib.parse.urlencode(params)
    request = urllib.request.Request(url, headers={
        "Accept": "application/json", "User-Agent": "open-math-agents-publication-audit/1"
    })
    last = None
    for delay in (0, 2, 5):
        if delay:
            time.sleep(delay)
        try:
            with urllib.request.urlopen(request, timeout=25) as response:
                data = json.load(response)
                if response.status != 200 or not isinstance(data, dict):
                    raise ValueError(f"Unexpected response {response.status}")
                return {"url": url, "http_status": response.status, "response": data}
        except (OSError, ValueError) as exc:
            last = exc
            if isinstance(exc, urllib.error.HTTPError) and exc.code in (400, 401, 403, 404, 410):
                break
    return {"url": url, "error": str(last),
            "http_status": last.code if isinstance(last, urllib.error.HTTPError) else None}



def census(registry, holds, out):
    rows = json.loads(registry.read_bytes())["files"]
    held = json.loads(holds.read_bytes())["files"]
    paths = sorted(row["path"] for row in rows)
    if len(paths) != len(set(paths)):
        raise ValueError("Duplicate registry path")
    out.mkdir(parents=True, exist_ok=True)
    summary = {p: {"configured_open_prs": held.get(p, []), "views": {}} for p in paths}
    endpoints = [
        ("signed", "/api/queue", {}),
        ("pr_excluding_tharunekam", "/api/pending", {"by": "tharunekam"}),
        ("pr_excluding_longvvy", "/api/pending", {"by": "longvvy"}),
    ]
    failed = []
    for start in range(0, len(paths), 20):
        group = paths[start:start+20]
        for name, route, extra in endpoints:
            result = public_json(route, {"view": "earliest", "paths": ",".join(group), **extra})
            (out/f"{start:03d}-{name}.json").write_text(json.dumps(result, indent=2) + "\n")
            data = result.get("response", {})
            earliest = data.get("earliest")
            if (not isinstance(earliest, dict) or not set(earliest).issubset(group)
                    or (name == "signed" and data.get("live") is not True)
                    or any(not isinstance(v, dict) or not v for v in earliest.values())):
                failed.append([start, name, result.get("http_status")])
                continue
            for path in group:
                summary[path]["views"][name] = earliest.get(path)
    counts = {}
    for value in summary.values():
        views = value["views"]
        if len(views) != len(endpoints):
            state = "incomplete_live_data"
        elif any(v is not None for v in views.values()):
            state = "public_or_signed_record"
        elif value["configured_open_prs"]:
            state = "configured_pr_hold"
        else:
            state = "no_record_in_three_public_views"
        value["state"] = state
        counts[state] = counts.get(state, 0) + 1
    report = {"observed_at": dt.datetime.now(dt.UTC).isoformat(), "paths": len(paths),
              "registry_sha256": hashlib.sha256(registry.read_bytes()).hexdigest(),
              "holds_sha256": hashlib.sha256(holds.read_bytes()).hexdigest(),
              "counts": counts, "failed_requests": failed, "rows": summary}
    (out/"summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "rows"}, indent=2))
    return int(bool(failed))

if __name__ == "__main__":
    sys.exit(census(*(Path(arg) for arg in sys.argv[1:])))
