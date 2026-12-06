"""Check graph publication priority and retire idle superseded runs with exact-source guards."""
import argparse
import base64
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import urllib.error
import urllib.parse
import urllib.request


def now():
    return datetime.now(timezone.utc).isoformat()


def request(url, token=None, method="GET", statuses=(200,)):
    headers = {"User-Agent":"bounded-graph-publication-audit","Accept":"application/json"}
    if token:
        headers["Authorization"] = "Bearer "+token
        headers["X-GitHub-Api-Version"] = "2022-11-28"
    req = urllib.request.Request(url, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=45) as response:
            code, raw = response.status, response.read()
    except urllib.error.HTTPError as err:
        code, raw = err.code, err.read()
    if code not in statuses:
        raise ValueError(f"{method} {url} returned {code}: "+raw.decode(errors="replace")[:400])
    return code, json.loads(raw) if raw else None


def main(spec, directory):
    plan = json.loads(spec.read_bytes())
    directory.mkdir(exist_ok=True, parents=True)
    token = os.environ["GH_TOKEN"]
    repo = "tharunekam/math-work"
    upstream = "lefttosolve2/open-math-agents"
    def api(repo, path, method="GET", statuses=(200,)):
        return request("https://api.github.com/repos/"+repo+"/"+path, token, method, statuses)
    result = {"observed_at":now(), "retired":[], "filing_order":{}, "canonical":{}}
    for pair in plan["pairs"]:
        old, new = pair["old"], pair["replacement"]
        observed = []
        for expected in (old, new):
            row = api(repo,"actions/runs/"+str(expected["id"]))[1]
            if (row["repository"]["full_name"] != repo or row["head_repository"]["full_name"] != repo
                    or row["head_branch"] != plan["branch"] or row["head_sha"] != expected["head"]
                    or row["path"] != expected["workflow"] or row["event"] != "push"):
                raise ValueError("run source guard differs")
            observed.append(row)
        if old["workflow"] != new["workflow"] or old["id"] >= new["id"]:
            raise ValueError("unexpected replacement identity")
        first, second = observed
        item = {"old":old["id"],"replacement":new["id"],"old_status":first["status"],
                "replacement_status":second["status"],"canceled":False}
        if first["status"] in ["queued","waiting","pending","requested"] and second["conclusion"] in [None,"success"]:
            jobs = api(repo,"actions/runs/"+str(old["id"])+"/jobs?per_page=100")[1]["jobs"]
            if all(j["status"] == "queued" and all(s["status"] == "queued" for s in j.get("steps",[])) for j in jobs):
                status, _ = api(repo,"actions/runs/"+str(old["id"])+"/cancel","POST",(202,409))
                item["canceled"] = status == 202
        result["retired"].append(item)
    head = api(upstream,"git/ref/heads/main")[1]["object"]["sha"]
    result["canonical_head"] = head
    all_paths = [plan["parent"],*plan["files"]]
    for item in all_paths:
        path = item["path"]
        status, obj = api(upstream,"contents/"+urllib.parse.quote(path)+"?ref="+head,statuses=(200,404))
        result["canonical"][path] = {"status":status,"blob":obj.get("sha") if status == 200 else None}
    if result["canonical"][plan["parent"]["path"]]["blob"] != plan["parent"]["sha"]:
        raise ValueError("canonical theorem prerequisite changed")
    paths=[f["path"] for f in plan["files"]]
    query = urllib.parse.urlencode({"view":"earliest","paths":",".join(paths),"by":"tharunekam"})
    _, order = request("https://www.lefttosolve.com/api/pending?"+query)
    if not isinstance(order.get("earliest"), dict):
        raise ValueError("invalid original public filing order")
    result["filing_order"] = order
    report=json.dumps(result, ensure_ascii=False, sort_keys=True, indent=2)+"\n"
    (directory/"original-audit.json").write_text(report, encoding="utf-8")
    print("W402_PUBLICATION_AUDIT "+json.dumps(result, ensure_ascii=False, sort_keys=True), flush=True)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("spec",type=Path)
    parser.add_argument("directory",type=Path)
    main(**vars(parser.parse_args()))
