"""Compile and compose the full width-45 resolution certificate with stock Lean 4.33.1."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha1,sha256
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import time

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"extrema"))
from check import BASE,COMPILER,PIN,kernel,audit,imports
from fingerprint import digest
from full import PREFIX,N,K,archive_bytes,generate
from geometry import merged,finish

DB_LANES=8
AUDIT="Erdos142Interval90."+PREFIX+".GeometricCoverage.covered"


def save(path,x):path.write_text(json.dumps(x,indent=2)+"\n")
def part(rows,i,total):return rows[i*len(rows)//total:(i+1)*len(rows)//total]
def pack(archive,build,files):
    with tarfile.open(archive,"w:gz",compresslevel=2) as t:
        for name in sorted(set(files)):
            path=build/name
            assert path.is_file() and path.name==name
            t.add(path,arcname=name)


def compile_common(prior,build):
    done=set()
    def put(name):
        if name in done or name=="Std":return
        if name in BASE:
            path,h=BASE[name];src=(prior/path).read_bytes()
            assert sha1(b"blob "+str(len(src)).encode()+b"\0"+src).hexdigest()==h
            (build/(name+".lean")).write_bytes(src)
        else:shutil.copyfile(HERE.parent/"lean"/(name+".lean"),build/(name+".lean"))
        for dep in imports(build/(name+".lean")):put(dep)
        kernel(build,name);done.add(name)
    put("GeometrySegments")
    return sorted(done)


def prepare(prior,b):
    raw=archive_bytes(HERE.parent/"search/catalogue-resolution")
    m=generate(raw,b);expected=json.loads((HERE/"width45-manifest.json").read_bytes())
    hashes={f.stem:sha256(f.read_bytes()).hexdigest() for f in b.glob("*.lean")}
    assert digest(hashes)==expected["all_sources_sha256"]
    assert sum(f.stat().st_size for f in b.glob("*.lean"))==expected["generated_bytes"]
    assert len(hashes)==expected["generated_files"] and m["operations"]==expected["operations"]
    m.update(worker=os.environ["GITHUB_SHA"],generated=expected,common=compile_common(prior,b))
    save(b/"manifest.json",m)
    pack("geometry-base.tar.gz",b,[p.name for p in b.iterdir() if p.is_file()])


def data(b,m,lane):
    names=part(m["vectors"],lane,DB_LANES)
    with ThreadPoolExecutor(2) as pool:list(pool.map(lambda name:kernel(b,name),names))
    files=[n+ext for n in names for ext in (".olean",".log",".command")]
    pack(f"vector-{lane}.tar.gz",b,files)


def preflight(b,m):
    for name in (m["table"],m["wires"]):kernel(b,name)
    timings={}
    for field in ("inputs","steps"):
        rows=m[field];samples=[rows[0],rows[len(rows)//2],rows[-1]]
        timings[field]={}
        for r in samples:
            begin=time.monotonic();kernel(b,r["module"])
            timings[field][r["module"]]=time.monotonic()-begin
    # Runners for the complete intervals are selected from measured representative checks.
    # The short final derivation is excluded from the normal-length cost estimate.
    time_source=max(timings["inputs"].values())
    time_step=max(list(timings["steps"].values())[:2])
    estimate=time_source*len(m["inputs"])+time_step*len(m["steps"])
    lanes=max(4,math.ceil(estimate/440))
    runner="ubuntu-slim";minutes=15
    if lanes>28:
        runner="ubuntu-24.04";minutes=180
        lanes=min(28,max(8,math.ceil(estimate/3600)))
    plan=dict(lanes=lanes,runner=runner,timeout=minutes,timings=timings,worker=m["worker"])
    save(b/"preflight.json",plan)
    with open(os.environ["GITHUB_OUTPUT"],"a") as f:
        print("matrix="+json.dumps({"lane":list(range(lanes))},separators=(",",":")),file=f)
        print("runner="+runner,file=f);print("minutes="+str(minutes),file=f)
    pack("global-database.tar.gz",b,[p.name for p in b.iterdir() if p.is_file()])


def lane_check(b,m,lane):
    plan=json.loads((b/"preflight.json").read_bytes());total=plan["lanes"]
    assert 0<=lane<total and plan["worker"]==m["worker"]
    keep=[];summaries={}
    for field in ("inputs","steps"):
        rows=part(m[field],lane,total);already=plan["timings"][field]
        for r in rows:
            name=r["module"]
            if name in already:assert (b/(name+".olean")).stat().st_size>0
            else:kernel(b,name)
            keep.extend(name+x for x in (".olean",".log",".command"))
        root=merged(b,PREFIX,N,K,rows,lane,field=="inputs")
        kernel(b,root["module"]);decl="Erdos142Interval90."+PREFIX+"."+root["local"]+".sound"
        check_name="Audit"+root["module"]
        checked=audit(b,check_name,[(root["module"],decl)])
        keep.extend(root["module"]+x for x in (".lean",".olean",".log",".command"))
        keep.extend((check_name+".jsonl",check_name+".command"))
        summaries[field]=dict(root=root,modules=[r["module"] for r in rows],axioms=checked)
    receipt=f"composition-lane-{lane:02}.json";save(b/receipt,summaries);keep.append(receipt)
    pack(f"resolution-lane-{lane:02}.tar.gz",b,keep)


def join(b,m,version):
    plan=json.loads((b/"preflight.json").read_bytes());reports=[json.loads((b/f"composition-lane-{i:02}.json").read_bytes()) for i in range(plan["lanes"])]
    roots={}
    for field in ("inputs","steps"):
        assert [n for r in reports for n in r[field]["modules"]]==[r["module"] for r in m[field]]
        root=merged(b,PREFIX,N,K,[r[field]["root"] for r in reports],900,field=="inputs")
        kernel(b,root["module"]);roots[field]=root
    name=finish(b,PREFIX,N,K,roots["inputs"],roots["steps"],m["supports"])
    kernel(b,name);axioms=audit(b,"AuditCompleteCatalogue",[(name,AUDIT)])
    save(b/"checker-result.json",dict(worker=m["worker"],lean=version,axioms=axioms,
        source_count=m["source_count"],derived_count=m["derived_count"],operations=m["operations"],
        final_id=m["terminal_id"],geometry_shards=len(m["inputs"]),resolution_shards=len(m["steps"]),
        supports=len(m["supports"]),sha256=m["generated"]["all_sources_sha256"],exit_status=0))


if __name__=="__main__":
    p=ArgumentParser();p.add_argument("mode",choices=["prepare","data","preflight","lane","join"]);p.add_argument("prior",type=Path);p.add_argument("build",type=Path);p.add_argument("--lane",type=int)
    a=p.parse_args();b=a.build.resolve();b.mkdir(exist_ok=True,parents=True)
    version=subprocess.check_output(["lean","+"+PIN,"--version"],text=True).strip();assert COMPILER in version
    if a.mode=="prepare":
        (b/"compiler.txt").write_text(version+"\n");prepare(a.prior.resolve(),b)
    else:
        m=json.loads((b/"manifest.json").read_bytes());assert m["worker"]==os.environ["GITHUB_SHA"]
        if a.mode=="data":data(b,m,a.lane)
        elif a.mode=="preflight":preflight(b,m)
        elif a.mode=="lane":lane_check(b,m,a.lane)
        else:join(b,m,version)
