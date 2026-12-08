"""Query exact submission paths in every public fork tip and read an existing claim archive."""
import concurrent.futures
import gzip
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


def inspect_heads(heads):
    fields=[]
    for h,sha in enumerate(heads):
        fields.append(f'head{h}:object(oid:{json.dumps(sha)}){{... on Commit{{oid}}}}')
        for k,path in enumerate(PATHS):
            fields.append(f'v{h}_{k}:object(expression:{json.dumps(sha+":"+path)}){{oid}}')
    query='{repository(owner:'+json.dumps(OWNER)+',name:'+json.dumps(NAME)+'){'+ ' '.join(fields) +'}}'
    data=api("https://api.github.com/graphql",{"query":query})
    if data.get("errors"):
        raise RuntimeError(str(data["errors"])[:750])
    raw=data["data"]["repository"]
    result={}
    for h,sha in enumerate(heads):
        assert raw[f"head{h}"]["oid"]==sha
        present={}
        for k,path in enumerate(PATHS):
            item=raw[f"v{h}_{k}"]
            if item is not None:
                present[path]=item["oid"]
        result[sha]=present
    return result


def inspect():
    refs=branches()
    heads=sorted(set(refs.values()))
    checked={}
    with concurrent.futures.ThreadPoolExecutor(3) as pool:
        for group in pool.map(inspect_heads, (heads[i:i+5] for i in range(0,len(heads),5))):
            checked.update(group)
    fresh=branches()
    delta=sorted(set(fresh.values())-checked.keys())
    for i in range(0,len(delta),5):
        checked.update(inspect_heads(delta[i:i+5]))
    assert set(fresh.values())<=checked.keys()
    for name,seq in SUBJECTS.items():
        scope={"proofs/"+i+".lean" for i in seq}|{f"reductions/{seq[0]}.R{k}.lean" for k in range(1,5)}
        hits={branch:{p:oid for p,oid in checked[sha].items() if p in scope}
              for branch,sha in fresh.items() if scope.intersection(checked[sha])}
        print("EXACT_FORK_PATHS",name,"refs",len(fresh),"unique_trees",len(set(fresh.values())),
              "hits",json.dumps(hits,separators=(",",":")),flush=True)
    save("complete-fork-census.json",{"timestamp":stamp(),"first_refs":refs,"fresh_refs":fresh,
                                     "paths":PATHS,"complete_tree_queries":checked})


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


{"fork":inspect,"claims":claims}[sys.argv[1]]()
