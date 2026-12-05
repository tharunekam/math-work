"""Verify the requested reductions from an immutable list of native Git tree objects."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

ROOTS = (
    "Erdos687.erdos_687.parts.i", "Erdos601.erdos_601", "wp-birch-and-swinnerton-dyer-conjecture",
    "mo-261700", "mo-450397", "opg-3-flow-conjecture.R2.H2.R1.H2",
    "Erdos713.erdos_713.parts.i.R1.H1.R1.H2.R1.H1.R1.H3.R1.H4",
    "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R3.H4")
TARGET_RE = re.compile(b"(?:" + b"|".join(re.escape(x.encode()) for x in ROOTS) + rb")\.R(?:0[1-9]|[1-9][0-9]?)\.lean$")
PADDED_RE = re.compile(rb"\.R0[1-9]\.lean\x00")
TARGET_PROBE = re.compile(b" (?:" + b"|".join(re.escape(x.encode()) for x in ROOTS) + rb")\.R(?:0[1-9]|[1-9][0-9]?)\.lean\x00")
OBJECT_LIST_SHA256 = "81d1ef3cb4cf06a44348e1ee2634580aacee20d91a89cb06539be55f913fab48"
REPO = "https://github.com/lefttosolve2/open-math-agents.git"
FORK = "https://github.com/tharunekam/open-math-agents.git"

def now():
    return datetime.now(timezone.utc).isoformat()

def expected_objects(path):
    raw=path.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=OBJECT_LIST_SHA256:
        raise ValueError("Object-list digest differs from the verified membership receipt")
    ids=raw.decode().splitlines()
    if len(ids)!=11824 or ids!=sorted(set(ids)) or any(not re.fullmatch(r"[0-9a-f]{40}",x) for x in ids):
        raise ValueError("Object-list membership changed")
    return ids

def inspect(oid,raw):
    if hashlib.sha1(b"tree "+str(len(raw)).encode()+b"\0"+raw).hexdigest()!=oid:
        raise ValueError("Git tree identity mismatch")
    matches=[]
    padded=[]
    if TARGET_PROBE.search(raw) or PADDED_RE.search(raw):
        pos=0
        while pos<len(raw):
            space=raw.index(b" ",pos)
            end=raw.index(b"\0",space+1)
            if end+21>len(raw):
                raise ValueError("Truncated tree entry")
            name=raw[space+1:end]
            if TARGET_RE.fullmatch(name) or re.search(rb"\.R0[1-9]\.lean$",name):
                entry=[name.decode("utf-8","surrogateescape"),raw[pos:space].decode(),raw[end+1:end+21].hex()]
                if TARGET_RE.fullmatch(name):matches.append(entry)
                if re.search(rb"\.R0[1-9]\.lean$",name):padded.append(entry)
            pos=end+21
    return {"oid":oid,"bytes":len(raw),"matches":matches,"padded":padded}

def run_git(folder,*args,data=None,timeout=120):
    env={**os.environ,"GIT_NO_LAZY_FETCH":"1","GIT_TERMINAL_PROMPT":"0"}
    return subprocess.run(["git","-C",str(folder),*args],input=data,capture_output=True,timeout=timeout,env=env)

@contextmanager
def reader(folder):
    with subprocess.Popen(["git","-C",str(folder),"--no-lazy-fetch","cat-file","--batch"],stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE,stderr=subprocess.DEVNULL) as p:
        try:yield p
        finally:p.stdin.close()

def fetch(work):
    folder,repo,oids=work
    with tempfile.TemporaryDirectory(dir=folder) as temp:
        run_git(temp,"init","--bare","--quiet").check_returncode()
        run_git(temp,"remote","add","origin",repo).check_returncode()
        run_git(temp,"config","remote.origin.promisor","true").check_returncode()
        run_git(temp,"config","remote.origin.partialclonefilter","tree:0").check_returncode()
        diagnostic=""
        try:
            p=run_git(temp,"-c","protocol.version=2","-c","fetch.negotiationAlgorithm=noop","fetch","--quiet","--no-tags",
                      "--no-auto-maintenance","--no-write-fetch-head","--recurse-submodules=no","--filter=tree:0",
                      "--stdin","origin",data=("\n".join(oids)+"\n").encode(),timeout=140)
            if p.returncode:diagnostic=p.stderr.decode(errors="replace")[-600:]
        except subprocess.TimeoutExpired:diagnostic="Native Git transfer timed out"
        rows=[]
        with reader(temp) as p:
            for oid in oids:
                p.stdin.write(oid.encode()+b"\n");p.stdin.flush()
                fields=p.stdout.readline().split()
                if fields==[oid.encode(),b"missing"]:continue
                if len(fields)!=3 or fields[:2]!=[oid.encode(),b"tree"]:raise ValueError("Unexpected native Git object")
                length=int(fields[2])
                raw=p.stdout.read(length)
                if len(raw)!=length or p.stdout.read(1)!=b"\n":raise ValueError("Incomplete native Git object")
                rows.append(inspect(oid,raw))
        return rows,diagnostic

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--objects",type=Path,required=True);p.add_argument("--out",type=Path,required=True)
    p.add_argument("--workers",type=int,default=3);p.add_argument("--batch",type=int,default=70)
    p.add_argument("--shard",type=int,default=0);p.add_argument("--shards",type=int,default=1)
    p.add_argument("--limit",type=int)
    opt=p.parse_args()
    if not(0<=opt.shard<opt.shards and 1<=opt.workers<=6 and opt.batch>=1):p.error("Invalid work split")
    ids=expected_objects(opt.objects)[opt.shard::opt.shards]
    if opt.limit is not None:ids=ids[:opt.limit]
    opt.out.mkdir(parents=True,exist_ok=True)
    output=opt.out/"observations.jsonl"
    saved={}
    if output.exists():
        for line in output.read_text().splitlines():
            record=json.loads(line)
            if record['oid'] in saved:raise ValueError("Repeated saved tree")
            saved[record['oid']]=record
    if not set(saved)<=set(ids):raise ValueError("Checkpoint belongs to another shard")
    errors=[];started=now()
    with output.open("a",buffering=1) as log, ThreadPoolExecutor(opt.workers) as pool:
        for repo in (REPO,FORK,REPO):
            missing=[x for x in ids if x not in saved]
            if not missing:break
            groups=[missing[i:i+opt.batch] for i in range(0,len(missing),opt.batch)]
            for i in range(0,len(groups),opt.workers):
                calls=[pool.submit(fetch,(opt.out,repo,batch)) for batch in groups[i:i+opt.workers]]
                diagnostics=[]
                for batch,future in zip(groups[i:i+opt.workers],calls):
                    rows,diag=future.result()
                    if diag or len(rows)!=len(batch):
                        errors.append({"repo":repo,"first":batch[0],"requested":len(batch),"returned":len(rows),"diagnostic":diag})
                        diagnostics.append(diag)
                    for rec in rows:
                        if rec['oid'] in saved or rec['oid'] not in batch:raise ValueError("Unexpected duplicate or unrequested tree")
                        saved[rec['oid']]=rec;log.write(json.dumps(rec,separators=(',',':'))+'\n')
                if i%(8*opt.workers)==0 or i+opt.workers>=len(groups):print(f"{now()} verified {len(saved)}/{len(ids)}",flush=True)
                if any(re.search(r'429|502|503|rate.limit|no space',d,re.I) for d in diagnostics):
                    time.sleep(12);break
    report={"started":started,"finished":now(),"manifest_sha256":OBJECT_LIST_SHA256,"targets":ROOTS,"shard":opt.shard,"shards":opt.shards,
            "eligible_tree_count":len(ids),"verified":len(saved),"missing":sorted(set(ids)-saved.keys()),
            "matched":{n:sum(any(row[0].startswith(n+".R") for row in r["matches"]) for r in saved.values()) for n in ROOTS},
            "padded_file_paths":sorted({entry[0] for r in saved.values() for entry in r["padded"]}),"errors":errors}
    (opt.out/"report.json").write_text(json.dumps(report,indent=2)+'\n')
    print("Complete" if len(saved)==len(ids) else "Unverified trees remain",flush=True)
    return 0 if len(saved)==len(ids) else 2

if __name__=="__main__":raise SystemExit(main())
