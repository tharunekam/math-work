"""Check graph publication priority and retire idle superseded runs with exact-source guards."""
import argparse
import base64
import hashlib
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
    if "signed_intake" in plan:
        intake = plan["signed_intake"]
        url = "contents/verification/oma-publication/ready.json?ref=" + intake["commit"]
        registered = api(repo, url)[1]
        ready = json.loads(base64.b64decode(registered["content"]))
        groups = intake.get("groups") or [{"key":"paired_submissions","ordered":intake["ordered"]}]
        staged_paths = []
        for group in groups:
            key, members = group["key"], group["ordered"]
            if key not in ("paired_submissions","submission_groups") or members not in ready[key]:
                raise ValueError("verified file order is absent from its signed intake")
            staged_paths.extend(members)
        if len(staged_paths) != len(set(staged_paths)):
            raise ValueError("the intake audit repeats a registered path")
        preserved = {}
        for path in staged_paths:
            row = next(item for item in ready["files"] if item["path"] == path)
            expected = next(f for f in plan["files"] if f["path"] == path)
            if row["blob"] != expected["blob"] or row["sha256"] != expected["sha256"]:
                raise ValueError("signed intake disagrees with checked worker file: " + path)
            receipt = api(repo, "contents/" + row["receipt"] + "?ref=" + intake["commit"])[1]
            raw = base64.b64decode(receipt["content"])
            verdict = json.loads(raw)
            if (hashlib.sha256(raw).hexdigest() != row["receipt_sha256"] or verdict["ok"] is not True
                    or verdict["file"] != path or verdict["verdict"] != "accepted" or verdict["errors"]):
                raise ValueError("changed genuine clean checker receipt: " + path)
            preserved[path] = {"git_blob":row["blob"], "sha256":row["sha256"],
                               "receipt_sha256":row["receipt_sha256"], "job":row["checker_job"]}
        result["signed_intake"] = {"commit":intake["commit"], "files":preserved}
    queue_query = urllib.parse.urlencode({"view":"earliest","paths":",".join(paths)})
    _, queue = request("https://www.lefttosolve.com/api/queue?"+queue_query)
    if not isinstance(queue.get("earliest"),dict):
        raise ValueError("invalid original signed-queue response")
    result["signed_queue"] = queue
    batch = plan.get("github_batch")
    if batch:
        fork = "tharunekam/open-math-agents"
        fork_head = api(fork,"git/ref/heads/"+batch["branch"])[1]["object"]["sha"]
        if fork_head != batch["head"]:
            raise ValueError("the verified six-file fork branch changed before publication")
        change = api(fork,"commits/"+fork_head+"?per_page=100")[1]
        files = {entry["filename"]:entry["sha"] for entry in change["files"] if entry["status"] == "added"}
        expected = {row["path"]:row["blob"] for row in plan["files"] if row["path"] in batch["files"]}
        if (files != expected or len(files) != len(change["files"]) or len(files) != 6
                or [r["sha"] for r in change["parents"]] != [batch["base"]] or change["commit"]["tree"]["sha"] != batch["tree"]):
            raise ValueError("the proposed PR differs from the six accepted original files")
        query = urllib.parse.urlencode({"state":"all","base":"main","head":"tharunekam:"+batch["branch"],"per_page":100})
        previous = api(upstream,"pulls?"+query)[1]
        # The PR endpoint requires by=. Its canonical no-author sentinel matches no GitHub login.
        unsigned_query = urllib.parse.urlencode({"view":"earliest","paths":",".join(batch["files"]),"by":"no-author-"})
        unsigned = request("https://www.lefttosolve.com/api/pending?"+unsigned_query)[1]
        if not isinstance(unsigned.get("earliest"),dict):
            raise ValueError("invalid unfiltered PR filing-order response")
        result["github_batch"]={"head":fork_head,"branch":batch["branch"],"base":batch["base"],"tree":batch["tree"],
                                "open_or_closed_prs":[{"number":p["number"],"state":p["state"],"head":p["head"]["sha"]} for p in previous],
                                "checked_files":files,"published_pr_order":unsigned}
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
