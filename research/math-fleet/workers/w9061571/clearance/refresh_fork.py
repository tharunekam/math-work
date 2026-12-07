"""Inspect original source-directory Git objects for every public fork tip."""
import gzip, hashlib, json, os, pathlib, subprocess, time
ROOT=pathlib.Path(os.environ.get('RUNNER_TEMP','/workspace/scratch/37814e3a7d5e'))/'a262-fork-read'
ROOT.mkdir(parents=True,exist_ok=True)
remote="https://github.com/tharunekam/open-math-agents.git"
os.environ["GIT_TERMINAL_PROMPT"]="0"
def run(*args,stdin=None):
    result=subprocess.run(args,input=stdin,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if result.returncode:
        raise RuntimeError(result.stderr.decode(errors="replace")[-3000:])
    return result.stdout
def census():
    return dict((ref.decode(),oid.decode()) for oid,ref in (l.split() for l in run("git","ls-remote","--heads",remote).splitlines()))
def git(*args,stdin=None):
    return run("git","-C",str(ROOT/"cache.git"),*args,stdin=stdin)
def fetch(oids):
    ids=sorted(set(oids))
    for j in range(0,len(ids),80):
        git("-c","protocol.version=2","fetch","--quiet","--no-tags","--filter=tree:0","--no-write-fetch-head","--depth=1","origin",*ids[j:j+80])
def objects(oids):
    ids=sorted(set(oids)); proc=subprocess.Popen(["git","-C",str(ROOT/"cache.git"),"cat-file","--batch"],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    for s in ids:
        proc.stdin.write((s+"\n").encode());proc.stdin.flush()
        header=proc.stdout.readline().split();assert len(header)==3,header
        oid,typ,size=header;size=int(size);body=proc.stdout.read(size);assert proc.stdout.read(1)==b"\n"
        assert oid.decode()==s and len(body)==size and hashlib.sha1(typ+b" "+str(size).encode()+b"\0"+body).hexdigest()==s
        yield s,typ.decode(),body
    proc.stdin.close();assert proc.wait()==0
def tree(body):
    p=0;out={}
    while p<len(body):
        sp=body.index(b" ",p);nul=body.index(b"\0",sp);name=body[sp+1:nul].decode("utf-8","surrogateescape")
        end=nul+21;assert end<=len(body) and name not in out
        out[name]=(body[p:sp].decode(),body[nul+1:end].hex());p=end
    return out
def green_guard(name):
    target="green14.w_3_15.r1.h2.r1.h3.r1.h1.r1.h2.r1.h4"
    stem=name.removesuffix(".lean")
    return stem==target or stem.startswith(target+".") or target.startswith(stem+".") and stem.startswith("green14.w_3_15")

def scan(refs):
    fetch(refs.values());commit_roots={}
    for s,t,b in objects(refs.values()):
        assert t=="commit" and b.startswith(b"tree ");commit_roots[s]=b.split(b"\n",1)[0][5:].decode()
    fetch(commit_roots.values());dirs={}
    watched=("proofs","reductions","statements","disproofs")
    for s,t,b in objects(commit_roots.values()):
        assert t=="tree";items=tree(b)
        dirs[s]={k:items[k][1] for k in watched if k in items}
    all_dirs={v for m in dirs.values() for v in m.values()};fetch(all_dirs)
    matches={}
    for s,t,b in objects(all_dirs):
        assert t=="tree";matches[s]={n:o for n,(mode,o) in tree(b).items() if "a262982" in n.lower() or "a67599" in n.lower() or green_guard(n.lower())}
    return dict(refs=refs,commit_to_root=commit_roots,root_to_source=dirs,source_to_family=matches)
run("git","init","--bare","-q",str(ROOT/"cache.git"));git("remote","add","origin",remote)
refs=census()
for attempt in range(4):
    start=time.strftime("%Y-%m-%dT%H:%M:%SZ",time.gmtime());packet=scan(refs);after=census()
    if after==refs:break
    refs=after
else:raise ValueError("Fork kept moving; retry only changed tips with this captured data")
packet["confirmed_utc"]=time.strftime("%Y-%m-%dT%H:%M:%SZ",time.gmtime())
packet["started_utc"]=start; packet["matching_families"]=["all A262982 family","all A67599 family","Green P110 target, every ancestor and every descendant"]
raw=json.dumps(packet,sort_keys=True,separators=(",",":")).encode();compressed=gzip.compress(raw,mtime=0)
out=pathlib.Path(os.environ.get('CENSUS_OUTPUT',str(ROOT/'result')))
out.mkdir(parents=True,exist_ok=True)
(out/'fork-source-trees.json.gz').write_bytes(compressed)
a262={}
for ref,oid in refs.items():
    ds=packet['root_to_source'][packet['commit_to_root'][oid]]
    a262[ref]={folder+'/'+name:blob for folder,tree_id in ds.items() for name,blob in packet['source_to_family'][tree_id].items() if 'a262982' in name.lower()}
own_path='proofs/oeis-a262982.R2.H1.lean'
active={ref:items[own_path] for ref,items in a262.items() if own_path in items}
summary={'utc':packet['confirmed_utc'],'refs':len(refs),'commits':len(packet['commit_to_root']),'directories':len(packet['source_to_family']),'matched_current_step':active,'gzip_sha256':hashlib.sha256(compressed).hexdigest(),'gzip_size':len(compressed)}
(out/'summary.json').write_text(json.dumps(summary,sort_keys=True,indent=2)+'\n')
print(json.dumps(summary,sort_keys=True))
