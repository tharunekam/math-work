"""Read public filing priority and bind original upstream PR paths to native Git trees."""
import argparse
import concurrent.futures
import datetime
import json
import os
from pathlib import Path
import subprocess
import urllib.parse
import urllib.request

HERE = Path(__file__).resolve().parent
PLAN = json.loads((HERE / "open-fleet-prs.json").read_text())
OUT = Path("release-readback")
OUT.mkdir(exist_ok=True)
UP = "https://github.com/" + PLAN["upstream"] + ".git"
FORK = "https://github.com/" + PLAN["fork"] + ".git"


def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def save(name, data):
    (OUT / name).write_text(json.dumps(data,indent=2,sort_keys=True) + "\n")


def path_set():
    files = {f["path"] for pr in PLAN["original_pr_paths"] for f in pr["paths"]}
    files.update(f["path"] for f in PLAN["extensions"])
    files.update(f["path"] for f in PLAN["monitored_signed_records"])
    return sorted(files)


def first_party(paths, label):
    result = {"paths":paths,"started_at":stamp(),"views":{},"errors":{}}
    def fetch(entry):
        tag, endpoint, other = entry
        query = urllib.parse.urlencode({"view":"earliest","paths":",".join(paths),**other})
        url = "https://lefttosolve.com/api/" + endpoint + "?" + query
        try:
            request = urllib.request.Request(url,headers={"User-Agent":"open-math-fleet-read-only"})
            with urllib.request.urlopen(request,timeout=35) as response:
                body = json.load(response)
                assert response.status == 200
            assert isinstance(body.get("earliest"), dict)
            assert not set(body["earliest"]).difference(paths)
            if tag == "signed":
                assert body.get("enabled") is True and body.get("live") is True
            else:
                assert body.get("asOf")
            result["views"][tag] = {"url":url,"at":stamp(),"body":body}
        except Exception as exc:
            result["errors"][tag] = str(exc)
    entries = [("signed","queue",{}),("pending_excluding_owner","pending",{"by":"tharunekam"}),
               ("pending_including_owner","pending",{"by":"longvvy"})]
    with concurrent.futures.ThreadPoolExecutor(3) as pool:
        list(pool.map(fetch,entries))
    result["finished_at"] = stamp()
    save(label + ".json",result)
    if label == "E1191":
        print("OMA_E1191_FRESH " + json.dumps(result,sort_keys=True),flush=True)
    else:
        print(label, "paths",len(paths),"responses",len(result["views"]),"errors",result["errors"],flush=True)
    return result


def original_pair():
    original = next(pr for pr in PLAN["original_pr_paths"] if pr["number"] == 226118)
    supplement = next(f for f in PLAN["extensions"] if f["number"] == 226118)
    return [original["paths"][0]["path"],supplement["path"]]


def remaining_site():
    omit = set(original_pair())
    paths = [p for p in path_set() if p not in omit]
    summaries = [first_party(paths[i:i+10], "filing-" + str(i//10+1)) for i in range(0,len(paths),10)]
    if any(row["errors"] for row in summaries):
        raise RuntimeError("A first-party authority was unavailable for one or more batches")


def git_trees():
    repo = Path("canonical-readonly")
    def run(*args):
        return subprocess.check_output(args, text=True).strip()
    def git(*args):
        return run("git","-C",str(repo),*args)
    head = run("git","ls-remote",UP,"refs/heads/main").split()[0]
    run("git","init","--quiet",str(repo))
    git("remote","add","origin",UP)
    git("fetch","--filter=blob:none","--depth=1","--no-tags","origin",head)
    assert git("rev-parse","FETCH_HEAD") == head
    table = {}
    paths = path_set()
    for folder in sorted({path.split("/",1)[0] for path in paths}):
        catalog = {}
        if git("ls-tree",head,folder):
            for entry in git("ls-tree",head + ":" + folder).splitlines():
                obj, name = entry.split("\t",1)
                catalog[folder+"/"+name] = obj.split()[2]
        for path in [p for p in paths if p.startswith(folder+"/")]:
            table[path] = catalog.get(path)
    advertised = {}
    for line in run("git","ls-remote","--heads",FORK).splitlines():
        sha, ref = line.split()
        advertised[ref.removeprefix("refs/heads/")] = sha
    rows = []
    for pr in PLAN["original_pr_paths"]:
        current = advertised.get(pr["fork_branch"])
        fs = [{"path":f["path"],"known_submitted_blob":f["reported_blob"],"canonical_blob":table[f["path"]]} for f in pr["paths"]]
        rows.append({"pr":pr["number"],"original_api_head":pr["original_head"],"advertised_fork_head":current,"files":fs})
    data = {"as_of":stamp(),"canonical":head,"paths":table,"open_prs":rows,"fork_heads_count":len(advertised)}
    save("canonical-and-fork.json",data)
    print("OMA_CURRENT_CANONICAL",head,"unique_paths",len(table),"present",
          json.dumps({p:b for p,b in table.items() if b},sort_keys=True),flush=True)
    print("OMA_PR_FORK_HEADS",json.dumps({r["pr"]:r["advertised_fork_head"] for r in rows}),flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("mode",choices=["pair","remaining","git"])
    choice = parser.parse_args().mode
    if choice == "pair":
        outcome = first_party(original_pair(),"E1191")
        if outcome["errors"]:
            raise RuntimeError("E1191 first-party read incomplete")
    elif choice == "remaining":
        remaining_site()
    else:
        git_trees()
