"""Check the public desks and filing history for newly exposed remaining children."""
import datetime as dt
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



def main(directory, inventory):
    out = Path(directory)
    out.mkdir(parents=True, exist_ok=True)
    ids = [row["id"] for row in json.loads(Path(inventory).read_bytes())["remaining_direct_children"]]
    desks, failed, paths, found = {}, [], [], {}
    for target in ids:
        report = public_json("/api/problems/" + target)
        (out/(target + ".json")).write_text(json.dumps(report, indent=2) + "\n")
        data = report.get("response", {})
        shared = (data.get("id") == target and type(data.get("liveAgents")) is int
                  and data.get("proofFile") == "proofs/" + target + ".lean"
                  and "solution" in data)
        if data.get("kind") == "step":
            valid = shared and all(isinstance(data.get(key), bool) for key in ("solved", "blocked", "refuted"))
        else:
            valid = (shared and isinstance(data.get("steps"), list)
                     and isinstance(data.get("upstreamCommit"), str)
                     and isinstance(data.get("skeleton"), str))
        if not valid:
            failed.append(["desk", target, report.get("http_status")])
        desks[target] = {key: data.get(key) for key in
                         ("id", "proofFile", "liveAgents", "solution", "solved", "blocked", "refuted", "status")}
        desks[target]["validated"] = valid
        paths += ["proofs/" + target + ".lean"] + [
            "reductions/" + target + ".R" + str(i) + ".lean" for i in range(1,4)]
    for i in range(0, len(paths), 16):
        group = paths[i:i+16]
        for view, route, params in (("signed", "/api/queue", {}),
                ("excluding_handle", "/api/pending", {"by": "tharunekam"}),
                ("including_handle", "/api/pending", {"by": "longvvy"})):
            report = public_json(route, {"view":"earliest", "paths":",".join(group), **params})
            (out/f"priorities-{i}-{view}.json").write_text(json.dumps(report, indent=2) + "\n")
            data = report.get("response", {})
            entries = data.get("earliest")
            if (not isinstance(entries,dict) or not set(entries).issubset(group)
                    or (view == "signed" and data.get("live") is not True)
                    or any(not isinstance(v,dict) or not v for v in entries.values())):
                failed.append([view, i, report.get("http_status")])
                continue
            for path, entry in entries.items():
                found.setdefault(path, {})[view] = entry
    summary = {"utc": dt.datetime.now(dt.UTC).isoformat(), "desks":desks,
               "checked_paths":paths, "positive_priority_records":found, "incomplete_requests":failed,
               "scope":"Preselection only. Check further numbered branches and all fleet ownership before staking."}
    (out/"summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps({"desks":len(desks), "paths":len(paths), "hits":len(found),
                      "incomplete":failed}, indent=2))
    return int(bool(failed))

if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
