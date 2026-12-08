"""Query exact submission paths in every public fork tip and read an existing claim archive."""
import concurrent.futures
import gzip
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
SUBJECTS = {
    "Sierpinski-H1": [SROOT+".R1.H2.R2.H1", SROOT+".R1.H2", SROOT],
    "A330073-143": ["oeis-a330073.R1.H1.R1.H1", "oeis-a330073.R1.H1", "oeis-a330073"],
    "E358-prime-mass": ["Erdos358.erdos_358.variants.prime_set_density_representation.R3.H1",
                        "Erdos358.erdos_358.variants.prime_set_density_representation"],
}
PATHS = sorted({p for seq in SUBJECTS.values() for p in
                [*("proofs/"+elem+".lean" for elem in seq),
                 *(f"reductions/{seq[0]}.R{k}.lean" for k in range(1,5))]})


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
    out={}
    for page in range(1,60):
        chunk=api(f"https://api.github.com/repos/{OWNER}/{NAME}/branches?per_page=100&page={page}")
        assert isinstance(chunk,list)
        out.update({elem["name"]:elem["commit"]["sha"] for elem in chunk})
        if len(chunk)<100:
            assert out
            return out
    raise RuntimeError("branch pagination incomplete")


def recover_tree_paths():
    import subprocess, tempfile

    refs = branches()
    frozen = set(refs.values())
    checkpoint = {}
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
    fill(frozen)
    latest = branches()
    fill(set(latest.values())-checkpoint.keys())
    assert set(latest.values())<=checkpoint.keys()
    for name,seq in SUBJECTS.items():
        scope={"proofs/"+i+".lean" for i in seq}|{f"reductions/{seq[0]}.R{k}.lean" for k in range(1,5)}
        hits={branch:{p:oid for p,oid in checkpoint[sha].items() if p in scope}
              for branch,sha in latest.items() if scope.intersection(checkpoint[sha])}
        print("EXACT_FORK_PATHS",name,"refs",len(latest),"unique_trees",len(set(latest.values())),
              "hits",json.dumps(hits,separators=(",",":")),flush=True)
    save("complete-fork-census.json",{"timestamp":stamp(),"first_refs":refs,"fresh_refs":latest,
                                     "paths":PATHS,"complete_tree_queries":checkpoint})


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


{"fork":recover_tree_paths,"claims":claims,"site":site}[sys.argv[1]]()
