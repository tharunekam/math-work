"""Inventory existing public subproblems of the finite prime-43 Erdős 1052 proof."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile
from audit_submission_priority import PROBLEM, TARGET, UPSTREAM, SITE, get, github, repository, now

CHILDREN = {61: (45, 2, 33554432, [13,19,43,61]), 71: (45,0,134217728,[13,19,31,43,71]),
            103: (45,2,134217728,[19,31,43,103]), 113: (45,1,33554432,[13,31,43,113]),
            127: (45,2,2147483648,[13,19,31,43,127])}
STATE = re.compile(r"\b([A-Za-z]\w*)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s*\{\s*([\d,\s]+)\}")
DECL = re.compile(r"(?m)^(?:\s*(?:protected\s+|private\s+)?)?(?:def|abbrev|theorem|lemma)\s+([A-Za-z_0-9.']+)")
PREFIX = PROBLEM + "."

def known_witnesses():
    original = Path(__file__).resolve().parent / "compact-candidate" / Path(TARGET).name
    raw = original.read_bytes()
    if hashlib.sha256(raw).hexdigest() != "5491662d1be59184d73145ae7e3863acb1c905577c017f47a3d64957dc199d06":
        raise ValueError("unexpected W114 SmallForest source")
    body = raw.decode().split("namespace MathFleet.W114.SmallForest", 1)[1].split("end MathFleet.W114.SmallForest", 1)[0]
    states = {m[1]: (int(m[2]),int(m[3]),int(m[4]),tuple(map(int,m[5].split(","))))
              for m in re.finditer(r"private def s(\d+) : Child := \((\d+),(\d+),(\d+),\[([0-9,]+)\]\)",body)}
    known = {(int(m[2]),*states[m[1]]):"v"+m[1] for m in re.finditer(r"private theorem v(\d+) : Fits (\d+) s\1 :=",body)}
    if len(known) != 32:
        raise ValueError("expected the 32 unconditional W114 SmallForest witnesses")
    return known

def cmd(*args):
    return subprocess.check_output(["git", *args], text=True)

def current_tree(folder):
    witnesses = known_witnesses()
    bare = folder / "public.git"
    cmd("clone", "--bare", "--depth=1", "--single-branch", "--branch=main", "--filter=blob:none",
        "https://github.com/" + UPSTREAM + ".git", str(bare))
    head = cmd("-C", str(bare), "rev-parse", "HEAD").strip()
    files = {}
    for area in ("reductions", "proofs"):
        listing = cmd("-C", str(bare), "ls-tree", head + ":" + area)
        for line in listing.splitlines():
            meta, name = line.split("\t", 1)
            if name.startswith(PREFIX) and name.endswith(".lean"):
                files[area + "/" + name] = meta.split()[-1]
    subs = []
    for path, blob in sorted(files.items()):
        if not path.startswith("reductions/"):
            continue
        text = cmd("-C", str(bare), "show", head + ":" + path)
        ds = list(DECL.finditer(text))
        for i, d in enumerate(ds):
            if not re.fullmatch(r"H\d+", d[1]):
                continue
            body = text[d.start():ds[i+1].start() if i+1<len(ds) else len(text)]
            states = []
            for m in STATE.finditer(body):
                lv, b, c, scale = map(int, m.groups()[1:5])
                fs = [int(z) for z in m[6].split(",") if z.strip()]
                states.append({"family": m[1], "level":lv, "lower":b, "threes":c, "scale":scale, "factors":fs,
                               "matches_direct_verified_non47": CHILDREN.get(b) == (lv,c,scale,sorted(fs)),
                               "matching_unconditional_W114_witness":witnesses.get((lv,b,c,scale,tuple(sorted(fs))))})
            sid = Path(path).stem + "." + d[1]
            subs.append({"id": sid, "declaration": d[1], "registered_by":path, "registered_blob":blob,
                         "canonical_proof": files.get("proofs/"+sid+".lean"),
                         "states":states,"declaration_excerpt":body[:2200]})
    return {"main":head, "tree_inventory_sha256":hashlib.sha256(json.dumps(files,sort_keys=True).encode()).hexdigest(),
            "all_existing_descendant_lean_paths": files, "declared_children":subs}

def historical():
    found = {}
    for search in (PROBLEM, PROBLEM+".R1"):
        res = github("search/issues", {"q": f'repo:{UPSTREAM} is:pr "{search}"', "per_page":100})
        if res["incomplete_results"] or res["total_count"] != len(res["items"]):
            raise ValueError("incomplete historical PR search")
        for it in res["items"]:
            found[it["number"]] = it
    def match(number):
        info = repository(UPSTREAM, f"pulls/{number}")
        files = []
        for n in range(1,32):
            page = repository(UPSTREAM, f"pulls/{number}/files", {"per_page":100,"page":n})
            files.extend(e["filename"] for e in page)
            if len(page)<100:
                break
        if len(files)!=info["changed_files"]:
            raise ValueError("incomplete diff for PR "+str(number))
        names = [x for x in files if x.startswith(("proofs/"+PREFIX,"reductions/"+PREFIX))]
        return {"pr":number,"head":info["head"]["sha"],"author":info["user"]["login"],
                "state":info["state"],"files_checked":len(files),"descendant_files":names}
    with ThreadPoolExecutor(2) as p:
        return list(p.map(match, sorted(found)))

def public_priority(paths):
    result = []
    for start in range(0,len(paths),20):
        group = paths[start:start+20]
        parameters = {"view":"earliest","paths":",".join(group)}
        signed = get(SITE+"/api/queue", parameters)
        pending = {name:get(SITE+"/api/pending",dict(parameters,by=name)) for name in ("tharunekam","julianibarz")}
        if not signed.get("enabled") or not signed.get("live") or any(not isinstance(x.get("earliest"),dict) for x in [signed,*pending.values()]):
            raise ValueError("one official live priority map is unavailable")
        result.append({"paths":group,"signed":signed,"all_author_prs_excluding":pending})
    return result

def audit(out):
    out.parent.mkdir(parents=True,exist_ok=True)
    data = {"observed_utc":now(),"target":TARGET,"verified_non47_sections":CHILDREN,"errors":{}}
    def retain(key,f):
        try:
            data[key]=f()
        except Exception as e:
            data["errors"][key]=str(e)
        out.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n")
    with tempfile.TemporaryDirectory() as tmp:
        retain("canonical", lambda:current_tree(Path(tmp)))
    retain("historical_prs", historical)
    known = set(data.get("canonical",{}).get("all_existing_descendant_lean_paths",{}))
    for item in data.get("canonical",{}).get("declared_children",[]):
        known.add("proofs/"+item["id"]+".lean")
    for pr in data.get("historical_prs",[]):
        known.update(pr["descendant_files"])
    # Include the next forty possible direct reduction numbers even when no such reduction has reached main.
    known.update("reductions/"+PROBLEM+f".R{n}.lean" for n in range(1,41))
    retain("public_queues", lambda:public_priority(sorted(known)))
    print(json.dumps({"main":data.get("canonical",{}).get("main"),
                      "descendants":data.get("canonical",{}).get("all_existing_descendant_lean_paths"),
                      "earliest":[[x["signed"]["earliest"],{n:v["earliest"] for n,v in x["all_author_prs_excluding"].items()}] for x in data.get("public_queues",[])],
                      "pr_files":[x for x in data.get("historical_prs",[]) if x["descendant_files"]],
                      "errors":data["errors"]},sort_keys=True))
if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path)
    audit(p.parse_args().output)
