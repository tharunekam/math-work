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
    "E358": ["Erdos358.erdos_358.variants.prime_set_density_representation.R3.H1","Erdos358.erdos_358.variants.prime_set_density_representation"],
    "Sier-R2": [SROOT+".R2.H2",SROOT],
    "Sier-R1": [SROOT+".R1.H2.R2.H1",SROOT+".R1.H2",SROOT],
    "E39": ["Erdos39.erdos_39.R3.H2.R1.H1","Erdos39.erdos_39.R3.H2","Erdos39.erdos_39"],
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


def canonical():
    targets=sorted(set(PATHS)|{
        "reductions/" + SROOT + ".R2.lean",
        "reductions/" + SROOT + ".R1.H2.R2.lean",
        "reductions/Erdos358.erdos_358.variants.prime_set_density_representation.R3.lean",
        "reductions/Erdos39.erdos_39.R3.H2.R1.lean",
    })
    loc=Path("official.git")
    subprocess.run(["git","init","--quiet","--bare",str(loc)],check=True)
    def git(*args):
        return subprocess.check_output(["git","-C",str(loc),*args],text=True,timeout=150)
    git("remote","add","origin","https://github.com/lefttosolve2/open-math-agents.git")
    git("fetch","--quiet","--no-tags","--depth=1","--filter=blob:none","origin","refs/heads/main")
    h=git("rev-parse","FETCH_HEAD").strip()
    raw=git("ls-tree","-r",h,"--",*targets)
    seen={s.split("\t")[1]:s.split()[2] for s in raw.splitlines()}
    print("CANONICAL_TREES",h,json.dumps(seen,separators=(",",":")),flush=True)
    save("canonical.json",{"timestamp":stamp(),"head":h,"requested":targets,"present":seen})

if sys.argv[1]=="site":
    site()
elif sys.argv[1]=="canonical":
    canonical()
else:
    raise SystemExit("Unknown scope")
