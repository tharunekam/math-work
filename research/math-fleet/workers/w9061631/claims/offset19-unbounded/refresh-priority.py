"""Query exact submission paths in every public fork tip and read an existing claim archive."""
import concurrent.futures
import gzip
import re
import subprocess
import urllib.parse
import json
import os
from pathlib import Path
import sys
import time
import urllib.error
import urllib.request
from datetime import datetime, timezone

OUT = Path("result")
OUT.mkdir(exist_ok=True)
OWNER = "tharunekam"
NAME = "open-math-agents"
SROOT = "SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture"
SUBJECTS = {"offset-unbounded": [SROOT+".R2.H2.R1.H2", SROOT+".R2.H2", SROOT]}
LEAF=SUBJECTS["offset-unbounded"][0]
PREREQ="reductions/"+SROOT+".R2.H2.R1.lean"
PARENT_CHILD="proofs/"+SROOT+".R2.H2.R1.H1.lean"
PATHS=sorted({*("proofs/"+s+".lean" for s in SUBJECTS["offset-unbounded"]),
              *(f"reductions/{LEAF}.R{i}.lean" for i in range(1,5)),
              "proofs/"+LEAF+".R1.H1.lean",PREREQ,PARENT_CHILD})



def stamp():
    return datetime.now(timezone.utc).isoformat()


def save(name, value):
    (OUT/name).write_text(json.dumps(value,indent=2,ensure_ascii=False)+"\n",encoding="utf-8")


def api(url, data=None):
    encoded = json.dumps(data).encode() if data is not None else None
    headers = {"User-Agent":"open-math-priority-reader", "Accept":"application/vnd.github+json",
               "Authorization":"Bearer "+os.environ["GH_TOKEN"], "Content-Type":"application/json"}
    for attempt in range(3):
        try:
            with urllib.request.urlopen(urllib.request.Request(url,data=encoded,headers=headers),timeout=45) as f:
                return json.load(f)
        except urllib.error.HTTPError as err:
            if err.code not in (429,500,502,503,504) or attempt==2:
                raise
            time.sleep(max(3*(attempt+1), int(err.headers.get("Retry-After", "0") or 0)))


def branches():
    text=subprocess.check_output(["git","ls-remote","--heads",f"https://github.com/{OWNER}/{NAME}.git"],text=True,timeout=90)
    refs={ref.removeprefix("refs/heads/"):sha for sha,ref in (line.split() for line in text.splitlines())}
    if OWNER=="tharunekam" and len(refs)<299: raise RuntimeError("Incomplete branch inventory")
    return refs

def recover_tree_paths():
    import subprocess, tempfile

    refs = branches()
    frozen = set(refs.values())
    checkpoint = {}
    if sys.argv[1]=="fork-delta":
        prior=json.loads(Path("previous/priority/fork/result/complete-fork-census.json").read_text())
        assert len(prior["fresh_refs"]) == 326
        delta = {key:sha for key,sha in refs.items() if prior["fresh_refs"].get(key) != sha}
        print("CHANGED_REFS", json.dumps(delta, sort_keys=True), flush=True)
        assert set(PATHS)<=set(prior["paths"])
        checkpoint.update({h:{k:v for k,v in obj.items() if k in PATHS} for h,obj in prior["complete_tree_queries"].items()})
        assert len(checkpoint)>=283
        print("IMPORTED_FULL_CENSUS",len(checkpoint),"fresh",len(frozen-checkpoint.keys()),flush=True)
    work = Path(tempfile.mkdtemp(prefix="fork-commits-and-trees-"))

    def git(*args, timeout=80, capture=True):
        proc = subprocess.run(["git","-C",str(work),*args],timeout=timeout,
                              stdout=subprocess.PIPE if capture else subprocess.DEVNULL,
                              stderr=subprocess.PIPE, check=False)
        if proc.returncode:
            raise RuntimeError("git "+args[0]+": "+proc.stderr.decode(errors="replace")[-600:])
        return (proc.stdout or b"").decode()

    def fetch_all(objects):
        fresh = sorted({oid for oid in objects if oid not in have})
        def part(group):
            if not group:
                return
            try:
                git("fetch","--depth=1","--no-tags","--no-write-fetch-head","--filter=tree:0",
                    "origin",*group,timeout=75,capture=False)
                have.update(group)
            except (RuntimeError,subprocess.TimeoutExpired):
                if len(group) <= 4:
                    raise
                mid = len(group)//2
                part(group[:mid])
                part(group[mid:])
        for i in range(0,len(fresh),32):
            part(fresh[i:i+32])

    def git_paths(heads):
        fetch_all(heads)
        roots = {sha:git("cat-file","-p",sha).splitlines()[0].split()[1] for sha in heads}
        fetch_all(roots.values())
        dirs = {}
        for root in set(roots.values()):
            paths = git("ls-tree",root,"--","proofs","reductions")
            dirs[root] = {line.split("\t",1)[1]:line.split()[2] for line in paths.splitlines()}
        trees = {sha for obj in dirs.values() for sha in obj.values()}
        fetch_all(trees)
        rels = {path.split("/",1)[1] for path in PATHS}
        items = {}
        for tree in trees:
            rows = git("ls-tree",tree,"--",*sorted(rels)).splitlines()
            items[tree] = {row.split("\t",1)[1]:row.split()[2] for row in rows}
        for head,root in roots.items():
            found = {}
            for path in PATHS:
                directory,base = path.split("/",1)
                tree = dirs[root].get(directory)
                if tree and base in items[tree]:
                    found[path] = items[tree][base]
            checkpoint[head] = found
        print("DECODED_GIT_TREES", len(heads), len(set(roots.values())), len(trees),flush=True)

    def rest_paths(heads):
        prefix = f"https://api.github.com/repos/{OWNER}/{NAME}/git/trees/"
        def rootdirs(sha):
            resp = api(prefix+sha)
            assert resp.get("truncated") is False and isinstance(resp.get("tree"),list)
            return sha,{o["path"]:o["sha"] for o in resp["tree"] if o["path"] in {"proofs","reductions"}}
        def dirnames(sha):
            resp = api(prefix+sha)
            assert resp["sha"]==sha and resp.get("truncated") is False and isinstance(resp.get("tree"),list)
            wanted = {p.split("/",1)[1] for p in PATHS}
            return sha,{o["path"]:o["sha"] for o in resp["tree"] if o["path"] in wanted}
        with concurrent.futures.ThreadPoolExecutor(6) as pool:
            dirs = dict(pool.map(rootdirs, sorted(heads)))
            trees = {oid for row in dirs.values() for oid in row.values()}
            print("REST_ROOT_TREES",len(dirs),len(trees),flush=True)
            items = dict(pool.map(dirnames,sorted(trees)))
        for head,row in dirs.items():
            checkpoint[head] = {p:items[row[d]][base] for p in PATHS for d,base in [p.split("/",1)]
                                if d in row and base in items[row[d]]}

    def fill(heads):
        if heads:
            try:
                git_paths(heads)
            except Exception as err:
                print("GIT_TREE_STAGE_FALLBACK",type(err).__name__,str(err)[:600],flush=True)
                rest_paths(heads-checkpoint.keys())

    git("init","--bare","--quiet")
    git("remote","add","origin",f"https://github.com/{OWNER}/{NAME}.git")
    have = set()
    fill(frozen-checkpoint.keys())
    latest = branches()
    fill(set(latest.values())-checkpoint.keys())
    assert set(latest.values())<=checkpoint.keys()
    for name,seq in SUBJECTS.items():
        scope=set(PATHS)
        hits={branch:{p:oid for p,oid in checkpoint[sha].items() if p in scope}
              for branch,sha in latest.items() if scope.intersection(checkpoint[sha])}
        print("EXACT_FORK_PATHS",name,"refs",len(latest),"unique_trees",len(set(latest.values())),
              "hits",json.dumps(hits,separators=(",",":")),flush=True)
    save("complete-fork-census.json",{"timestamp":stamp(),"first_refs":refs,"fresh_refs":latest,
                                     "paths":PATHS,"complete_tree_queries":checkpoint})


RESULT=OUT
timestamp=stamp
NEEDLES=[seq[0].lower() for seq in SUBJECTS.values()]
SCOPE=re.compile("|".join(re.escape(x) for x in NEEDLES),re.I)
def git(repo, *args, data=None):
    return subprocess.check_output(["git", "-c", "protocol.version=2", "-c", "gc.auto=0",
                                    "--git-dir=" + str(repo), *args], input=data, timeout=240)


def initial(local, owner):
    local = Path(local + ".git")
    subprocess.run(["git", "init", "--quiet", "--bare", str(local)], check=True)
    git(local, "remote", "add", "origin", "https://github.com/" + owner + ".git")
    git(local, "config", "remote.origin.promisor", "true")
    git(local, "config", "remote.origin.partialclonefilter", "blob:none")
    return local


def refs(repo, pattern):
    lines = git(repo, "ls-remote", "--heads", "origin", pattern).decode().splitlines()
    ans = {ref.removeprefix("refs/heads/"): sha for sha, ref in (line.split() for line in lines)}
    assert ans
    return ans


def fetch(repo, ids, commits):
    ids = sorted(set(ids))
    for i in range(0, len(ids), 55):
        part = ("\n".join(ids[i:i+55]) + "\n").encode()
        extra = ["--filter=blob:none", "--depth=1"] if commits else ["--no-filter"]
        git(repo, "-c", "fetch.negotiationAlgorithm=noop", "fetch", "--quiet", "--no-tags",
            "--no-write-fetch-head", *extra, "--stdin", "origin", data=part)


def worker():
    repo = initial("claims", "tharunekam/math-work")
    control_rows = {}
    for branch, path, field in [
        ("agent-operations", "research/agent-operations/CONTROL.json", "tasks"),
        ("math-fleet-control", "research/math-fleet/CONTROL.json", "targets"),
    ]:
        tip = refs(repo, "refs/heads/" + branch)[branch]
        fetch(repo, [tip], True)
        blob = git(repo, "rev-parse", tip + ":" + path).decode().strip()
        fetch(repo, [blob], False)
        data = json.loads(git(repo, "cat-file", "blob", blob))
        control_rows[branch] = {"tip": tip, "blob": blob, "matches": {
            k: v for k, v in data[field].items() if any(needle in json.dumps([k, v]).lower() for needle in NEEDLES)
        }}
    save("control-owners.json", control_rows)
    rows = refs(repo, "refs/heads/research/math-fleet/w*")
    save("worker-refs.json", rows)
    fetch(repo, rows.values(), True)
    objects = {}
    for name, sha in rows.items():
        worker = re.match(r"w[0-9]+", name.rsplit("/", 1)[-1]).group()
        folder = "research/math-fleet/workers/" + worker
        for item in git(repo, "ls-tree", "-r", "-z", sha, "--", folder).split(b"\0"):
            if not item:
                continue
            meta, path = item.decode().split("\t", 1)
            if re.search(r"claim|state|status|reservation|handoff", path, re.IGNORECASE):
                objects.setdefault(meta.split()[2], []).append((name, path))
    ids = sorted(objects)
    fetch(repo, ids, False)
    buf = git(repo, "cat-file", "--batch", data=("\n".join(ids) + "\n").encode())
    import gzip
    index = gzip.open(RESULT / "worker-records.jsonl.gz", "wt", encoding="utf-8")
    pos, hits = 0, []
    for sha in ids:
        end = buf.index(b"\n", pos)
        fields = buf[pos:end].split()
        assert fields[0].decode() == sha and fields[1] == b"blob"
        size = int(fields[2])
        body = buf[end+1:end+1+size]
        pos = end + size + 2
        contents = body.decode(errors="replace")
        index.write(json.dumps({"blob":sha,"locations":objects[sha],"text":contents},ensure_ascii=False)+"\n")
        if SCOPE.search(contents) or any(needle in contents.lower() for needle in NEEDLES):
            hits.append({"blob": sha, "locations": objects[sha], "exact": bool(SCOPE.search(contents)),
                         "text": contents})
    index.close()
    for label,seq in SUBJECTS.items():
        needle=seq[0].lower()
        print("CONTROL_MATCHES",label,json.dumps({b:{k:v for k,v in data["matches"].items() if needle in json.dumps([k,v]).lower()} for b,data in control_rows.items()},separators=(",",":")),flush=True)
        matched = []
        for val in hits:
            if needle in val["text"].lower():
                try:
                    obj=json.loads(val["text"]); info={k:obj.get(k) for k in ["problem_id","status","worker","run_id"]}
                except Exception:
                    info={}
                matched.append([val["blob"],val["locations"][0],info])
        print("WORKER_EXACT_CONTENT",label,json.dumps(matched,separators=(",",":")),flush=True)
    print("WORKER_CENSUS", len(rows), len(ids), "exact_hits", sum(v["exact"] for v in hits), flush=True)
    save("worker-claims.json", {"fetched_at": timestamp(), "ref_count": len(rows),
                                "claim_blobs": len(ids), "hits": hits})




def original_fork():
    url="https://api.github.com/repos/ashdw86/open-math-agents/branches?per_page=100&page="
    all_refs={}
    for i in range(1,96):
        rows=api(url+str(i))
        all_refs.update({v["name"]:v["commit"]["sha"] for v in rows})
        if len(rows)<100:
            break
    else:
        raise RuntimeError("Original author page inventory not exhausted")
    candidates={k:v for k,v in all_refs.items() if re.search(r"sierpin|egypt",k,re.I)}
    def pathset(pair):
        branch,oid=pair
        out={}
        for path in PATHS:
            url="https://api.github.com/repos/ashdw86/open-math-agents/contents/"+path+"?ref="+oid
            try:
                value=api(url)
                out[path]=value["sha"]
            except urllib.error.HTTPError as err:
                if err.code!=404: raise
        return [branch,{"sha":oid,"paths":out}]
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        got=dict(pool.map(pathset,candidates.items()))
    print("AUTHOR_REFS",len(all_refs),"SOURCE_NAMED",json.dumps(got,separators=(",",":")),flush=True)
    save("original-author-branches.json",{"refs":all_refs,"target_names":got})

def claims():
    loc=next(Path("archive").rglob("worker-records.jsonl.gz"))
    count=0
    hits={name:[] for name in SUBJECTS}
    with gzip.open(loc,"rt",encoding="utf-8") as stream:
        for line in stream:
            row=json.loads(line)
            count+=1
            for name,seq in SUBJECTS.items():
                if seq[0].lower() in row["text"].lower():
                    hits[name].append({"blob":row["blob"],"locations":row["locations"],
                                       "context":row["text"][:750]})
    assert count>=1795
    for name,vals in hits.items():
        print("EXACT_WORKER_RECORDS",name,"total",count,"hits",json.dumps(vals,separators=(",",":")),flush=True)
    save("worker-results.json",{"artifact":16156024648,"total":count,"hits":hits})


def get(url, github=False):
    headers = ["-H", "User-Agent: open-math-fleet-priority-reader"]
    if github:
        headers += ["-H", "Authorization: Bearer " + os.environ["GH_TOKEN"]]
    run = subprocess.run(["curl", "--fail", "--silent", "--show-error", "--location",
                          "--max-time", "40", "--retry", "2", *headers, url],
                         check=True, stdout=subprocess.PIPE, text=True)
    return json.loads(run.stdout)


def site():
    host = "https://www.lefttosolve.com/api/"
    paths = ",".join(PATHS)
    def check(options):
        key, url = options
        try:
            data = get(url)
            if key in [seq[0] for seq in SUBJECTS.values()]:
                assert data["id"] == key
                print("DESK", key, {k: data[k] for k in ("solved", "refuted", "blocked", "liveAgents")}, flush=True)
            else:
                assert isinstance(data["earliest"], dict)
                print("FILING", key, json.dumps(data["earliest"], separators=(",", ":")), flush=True)
            save(key+".json", {"as_of":stamp(),"url":url,"data":data})
            return True
        except Exception as error:
            print("INCOMPLETE", key, str(error), flush=True)
            return False
    reqs = [(p, host+"problems/"+p) for p in [seq[0] for seq in SUBJECTS.values()]]
    reqs.extend((name, host+route+"?"+urllib.parse.urlencode(opt)) for name, route, opt in [
        ("signed","queue",{"view":"earliest","paths":paths}),
        ("public-a","pending",{"view":"earliest","by":"tharunekam","paths":paths}),
        ("public-b","pending",{"view":"earliest","by":"longvvy","paths":paths})])
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        okay = list(pool.map(check, reqs))
    if not all(okay):
        raise RuntimeError("The labelled intake data is incomplete")


def production():
    host="https://www.lefttosolve.com/api/"
    labels=[("canonical-parent","problems/"+SROOT+".R2.H2"),("proposed-child","problems/"+LEAF)]
    for name,kind,action in [("signed","queue",None),("public-a","pending","tharunekam"),("public-b","pending","longvvy")]:
        query={"view":"earliest","paths":",".join(PATHS)}
        if action: query["by"]=action
        labels.append((name,kind+"?"+urllib.parse.urlencode(query)))
    def read(pair):
        key,route=pair
        req=urllib.request.Request(host+route,headers={"User-Agent":"open-math-fleet-public-priority"})
        try:
            with urllib.request.urlopen(req,timeout=40) as f: data=json.load(f)
        except urllib.error.HTTPError as err:
            if key=="proposed-child" and err.code==404:
                data={"desk_http":404,"status":"parent reduction pending"}
            else: raise
        if key in ("signed","public-a","public-b"):
            assert isinstance(data["earliest"],dict)
            summary=data["earliest"]
        elif "id" in data:
            assert data["id"]==route.split("/")[-1]
            summary={k:data.get(k) for k in ["id","solved","refuted","blocked","liveAgents"]}
        else:
            assert key=="proposed-child" and data["desk_http"]==404
            summary=data
        print("LIVE",key,json.dumps(summary,separators=(",",":")),flush=True)
        save(key+".json",{"utc":stamp(),"url":host+route,"body":data})
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        list(pool.map(read,labels))

if sys.argv[1]=="workers":
    worker()
elif sys.argv[1] in ("fork","fork-delta"):
    recover_tree_paths()
elif sys.argv[1]=="original":
    OWNER="ashdw86"
    recover_tree_paths()
elif sys.argv[1]=="canonical":
    tip=api("https://api.github.com/repos/lefttosolve2/open-math-agents/branches/main")["commit"]["sha"]
    rows={}
    for path in PATHS:
        url="https://api.github.com/repos/lefttosolve2/open-math-agents/contents/"+path+"?ref="+tip
        try: rows[path]=api(url)["sha"]
        except urllib.error.HTTPError as e:
            if e.code!=404: raise
            rows[path]=None
    print("CANONICAL",tip,json.dumps(rows,separators=(",",":")),flush=True)
    save("canonical.json",{"timestamp":stamp(),"head":tip,"paths":rows})
    production()
else:
    raise SystemExit("unknown verification job")
