"""Collect immutable local claim/handoff records from one observed math-work ref snapshot."""
import base64, collections, datetime, gzip, hashlib, json, os, pathlib, re, subprocess, time
from pathlib import Path

def git(*args, data=None, check=True):
    return subprocess.run(["git", "-c", "fetch.negotiationAlgorithm=noop", "-c", "gc.auto=0", *args],
        input=data, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=check, timeout=240)

def json_bytes(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()

old_date = "2026-12-05T02:23:30Z"
cutoff = int(datetime.datetime.fromisoformat(old_date.replace("Z","+00:00")).timestamp())
origin = "https://github.com/tharunekam/math-work.git"
Path("store").mkdir()
os.chdir("store")
git("init", "--bare", "-q")
git("remote", "add", "origin", origin)
git("config", "remote.origin.promisor", "true")
git("config", "remote.origin.partialclonefilter", "tree:0")
heads = {}
list_time = datetime.datetime.now(datetime.timezone.utc).isoformat()
def get_heads():
    rows=git("ls-remote","--heads","origin","refs/heads/research/math-fleet/*",
             "refs/heads/agent-operations","refs/heads/math-fleet-control").stdout.decode().splitlines()
    return {name.removeprefix("refs/heads/"):sha for sha,name in (line.split("\t") for line in rows)}
heads=get_heads()
assert "agent-operations" in heads and "math-fleet-control" in heads and len(heads)>105

def fetch(oids,kind,depth=1,chunk=280):
    oids=list(dict.fromkeys(oids))
    flags=["--depth="+str(depth)] if kind!="blob" else []
    filt="blob:none" if kind=="trees" else "tree:0"
    for i in range(0,len(oids),chunk):
        wanted=oids[i:i+chunk]
        r=git("fetch","-q","--no-tags","--no-write-fetch-head","--no-auto-maintenance","--recurse-submodules=no",
              "--filter="+filt,*flags,"--stdin","origin",data=("\n".join(wanted)+"\n").encode(),check=False)
        if r.returncode and kind!="blob":
            raise ValueError("Failed git fetch: "+r.stderr.decode(errors="replace")[-500:])
        if kind=="blob":
            test=git("--no-lazy-fetch","cat-file","--batch-check",data=("\n".join(wanted)+"\n").encode()).stdout.splitlines()
            if len(test)!=len(wanted) or any(b" blob " not in row for row in test):
                raise ValueError("Incomplete selected coordination blob fetch")

fetch(heads.values(),"commits",depth=200)
baseline={}
for ref,sha in heads.items():
    lines=git("log","--first-parent","-200","--format=%H %ct",sha).stdout.decode().splitlines()
    baseline[ref]=next((l.split()[0] for l in lines if int(l.split()[1])<=cutoff),None)
tree_targets=set(heads.values())|{v for v in baseline.values() if v}
# A new temporary repository guarantees the second fetch requests trees even when
# commit objects were already received using tree:0.
os.chdir("..")
Path("work").mkdir()
os.chdir("work")
git("init","--bare","-q")
git("remote","add","origin",origin)
git("config","remote.origin.promisor","true")
git("config","remote.origin.partialclonefilter","blob:none")
fetch(tree_targets,"trees")
alias={
 "687":re.compile(r"(?:erd[oöő]s(?:problems(?:\.com)?)?[\s._/#-]*(?:problems?[\s._/#-]*)?|(?<!\w)#)687(?!\d)|(?:maximal|maximum|prime)[ -]+(?:interval|length|gap)[^\n]{0,40}(?:prime[- ]residue|covering congruences)",re.I),
 "bsd":re.compile(r"birch[._\s–—/-]+(?:and[._\s–—/-]+)?swinnerton[._\s–—/-]*dyer|birchswinnertondyer|\bBSD\s+conjecture\b|[\"'](?:bsd|bsd-conjecture)[\"']",re.I),
 "261700":re.compile(r"(?<!\d)261700(?!\d)|isoperimetric.{0,65}invisibil|invisibil.{0,65}isoperimetric|SharpProduct|Beer convexity|shape that balances",re.I),
 "450397":re.compile(r"(?<!\d)450397(?!\d)|maximal.{0,28}unramified.{0,65}(?:Galois|realiz)|inverse.{0,12}Galois.{0,50}unramified|variant of the inverse Galois|IsMaximalUnramifiedRealization",re.I)
}
def aliases(value):
    return [k for k,pattern in alias.items() if pattern.search(value)]
metadata=re.compile(r"(claim|tracking|registry|control|status|state|task|assignment|lease|handoff|publish(?:er)?[-_ ]?ready|ready[-_ ]for[-_ ]publish|intake|release|ownership|selected|deconflict|active[-_]target|current[-_]target|queue|fleet[-_]audit)",re.I)
ready_file=re.compile(r"(publisher[-_]ready|ready[-_]for[-_]publish|ready[-_]to[-_]publish)",re.I)
fields=("active_target","active_problem","target","problem","problem_id","task","task_id","run_id","owner","worker","scope","phase","status","expires_at","branch","worker_branch","source","url","sha256","path","updated_at")
def selected(path):
    p=Path(path);name=p.name
    if p.suffix.lower() not in (".json",".jsonl",".md",".txt",".yaml",".yml",".csv",".tsv",".toml"):return False
    if metadata.search(name) or aliases(path):return True
    if re.search(r"(?:^|/)(?:claims?|assignments?|agent-operations|publish-intents?)/",path,re.I):return True
    return bool(re.search(r"(?:^|/)(?:workers/w[0-9]+/|lefttosolve/[^/]+/)(?:README|PROGRESS|PLAN|RUN|CHECKPOINT|HANDOFF|CLAIM)(?:[._-]|$)",path,re.I))

tree_data={}
def files(sha):
    if sha not in tree_data:
        records={}
        all_paths=[]
        for row in git("--no-lazy-fetch","ls-tree","-rz",sha).stdout.split(b"\0"):
            if not row: continue
            header,rawname=row.split(b"\t",1);path=rawname.decode(errors="replace")
            if aliases(path): all_paths.append(path)
            if header.split()[1]==b"blob" and selected(path):records[path]=header.split()[-1].decode()
        tree_data[sha]=(records,all_paths)
    return tree_data[sha]

current=collections.defaultdict(set);old=set();path_matches=collections.defaultdict(set)
for ref,sha in heads.items():
    records,all_paths=files(sha)
    for path,oid in records.items():current[oid].add((ref,path))
    for path in all_paths:
        for key in aliases(path):path_matches[key].add((ref,path))
    if baseline[ref]:old.update(files(baseline[ref])[0].values())
fetch(current,"blob")
evidence={}; ready=[]; scanned=0; selected_bytes=0
for oid,locs in current.items():
    raw=git("--no-lazy-fetch","cat-file","blob",oid).stdout
    selected_bytes+=len(raw);scanned+=1
    txt=raw.decode(errors="replace")
    vals=[]
    try:doc=json.loads(txt)
    except ValueError:doc=None
    if isinstance(doc,dict):
        vals={k:str(doc[k])[:180] for k in fields if k in doc and isinstance(doc[k],(str,int))}
    locs=sorted(locs)
    paths=sorted({path for ref,path in locs}); refs=sorted({ref for ref,path in locs})
    kset=set(aliases(txt))|{k for path in paths for k in aliases(path)}
    for key in sorted(kset):
        examples=[]; matched_fields={}
        if isinstance(doc,dict):
            matched_fields={k:v for k,v in (vals or {}).items() if alias[key].search(v)}
        for m in alias[key].finditer(txt):
            left=max(0,txt.rfind("\n",max(0,m.start()-80),m.start())+1,m.start()-75)
            right=txt.find("\n",m.end(),m.end()+100)
            snippet=re.sub(r"\s+"," ",txt[left:right if right>=0 else m.end()+95]).strip()
            if snippet not in examples:examples.append(snippet)
            if len(examples)>=3:break
        evidence.setdefault(key,[]).append(dict(oid=oid,paths=paths,refs=refs,head_fields=vals,
                                           matched_fields=matched_fields,examples=examples))
    if oid not in old and (any(ready_file.search(path) for path in paths) or
       (isinstance(doc,dict) and any(str(doc.get(k,"")).lower().replace("-","_").replace(" ","_")=="ready_for_publish"
                                     for k in ["status","phase","handoff_status","publication_status"]))):
        ready.append(dict(oid=oid,paths=paths,refs=refs,head_fields=vals))
end_heads=get_heads()
changes={r:{"observed":heads.get(r),"final":end_heads.get(r)} for r in sorted(heads.keys()|end_heads.keys()) if heads.get(r)!=end_heads.get(r)}
report={"schema":1,"observed_at":list_time,"comparison_date":old_date,"comparison":"Previous first-parent commit at or before comparison_date within 200 commits; this reconstructs tree content and does not prove historical lifetime of a ref.",
 "source_selection":"All fleet branch tips, both registry tips, claim/lease/status/task/handoff/active-target and related documents; case-insensitive target and alias search of all tree paths. Historical ready filtering uses the union of selected immediate records in comparison trees.",
 "refs":heads,"baseline":baseline,"ref_changes_during_read":changes,
 "unique_metadata_blobs":scanned,"metadata_bytes_read":selected_bytes,
 "candidate_evidence":evidence,"candidate_paths":{k:sorted(v) for k,v in path_matches.items()},
 "explicit_new_ready":ready,"completed_at":datetime.datetime.now(datetime.timezone.utc).isoformat()}
os.chdir("..")
Path("receipt").mkdir()
buf=json_bytes(report);Path("receipt/claims-audit.json").write_bytes(buf)
packed=gzip.compress(buf,mtime=0);h=hashlib.sha256(buf).hexdigest()
print("AUDIT_COUNTS",len(heads)-2,scanned,selected_bytes,len(ready),{k:len(v) for k,v in evidence.items()},len(changes))
print("AUDIT_RESULT",len(buf),h,len(packed))
for start in range(0,len(packed),1800):
    print("AUDIT_GZIP",start,base64.b64encode(packed[start:start+1800]).decode())
