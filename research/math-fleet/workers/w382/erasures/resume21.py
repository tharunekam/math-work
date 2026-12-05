"""Finish the unprocessed portion of the independently enumerated 21-point catalogue."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
from stream_census import BLOCK,compute
from verify import all_rows
from whole_halves import CATALOGUES,digest

HERE=Path(__file__).resolve().parent
FIRST=4194304
LANES=8
TOTAL,IDENTITY=CATALOGUES[21]

def write(path,value):
    path.write_text(json.dumps(value,indent=2)+"\n")

def prefix():
    metadata=json.loads((HERE/"progress21/first-4194304.json").read_bytes())
    archive=HERE/"progress21/first-4194304.jsonl.gz"
    assert digest(archive)==metadata["manifest_gzip_sha256"]
    raw=gzip.decompress(archive.read_bytes())
    assert hashlib.sha256(raw).hexdigest()==metadata["manifest_sha256"]
    entries=[json.loads(s) for s in raw.splitlines()]
    assert [(r["first"],r["stop"]) for r in entries]==[(i,i+BLOCK) for i in range(0,FIRST,BLOCK)]
    for r in entries:
        assert r["profiles"]==r["stop"]-r["first"]
        assert r["nodes"]==2*r["leaves"]-r["profiles"]
    for key in ("profiles","nodes","leaves","gzip_bytes"):
        assert sum(r[key] for r in entries)==metadata["totals"][key]
    return metadata,entries

def bounds(lane):
    blocks=(TOTAL-FIRST+BLOCK-1)//BLOCK
    begin=FIRST+(blocks*lane//LANES)*BLOCK
    end=min(TOTAL,FIRST+(blocks*(lane+1)//LANES)*BLOCK)
    return begin,end

def stage(catalogue,solver,dest,lane):
    assert 0<=lane<LANES
    assert catalogue.stat().st_size==8*TOTAL and digest(catalogue)==IDENTITY
    prior,entries=prefix()
    dest.mkdir(parents=True,exist_ok=True);rows=all_rows();results=[]
    start,stop=bounds(lane)
    with catalogue.open("rb") as f:
        if lane==0:
            for old in entries:
                data=f.read(8*old["profiles"])
                assert hashlib.sha256(data).hexdigest()==old["catalogue_block"]
            print("All 512 original block identities match the independent lookahead catalogue",flush=True)
        f.seek(8*start)
        for first in range(start,stop,BLOCK):
            end=min(stop,first+BLOCK)
            data=f.read(8*(end-first))
            assert len(data)==8*(end-first)
            values=struct.iter_unpack("<Q",data)
            previous=-1
            for (word,) in values:
                assert word>previous and word.bit_count()==21
                previous=word
            path=dest/f"continuation-{first:07}.jsonl.gz"
            result=compute(data,21,solver,rows,path)
            assert result["profiles"]==end-first and digest(path)==result["gzip_sha256"]
            result.update(first=first,stop=end,catalogue_block=hashlib.sha256(data).hexdigest(),archive=path.name)
            results.append(result)
            if len(results)%16==0:print("Verified through index",end,flush=True)
    write(dest/f"continuation-lane{lane}.json",dict(lane=lane,worker=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],
          binary_sha256=digest(solver),catalogue_sha256=IDENTITY,first=start,stop=stop,blocks=results))

def join(catalogue,dest):
    assert digest(catalogue)==IDENTITY and catalogue.stat().st_size==8*TOTAL
    meta,prior=prefix()
    allrows=list(prior);source=[]
    for index in range(LANES):
        item=json.loads((dest/f"continuation-lane{index}.json").read_bytes())
        assert item["worker"]==os.environ["GITHUB_SHA"] and item["run"]==os.environ["GITHUB_RUN_ID"]
        assert item["lane"]==index and (item["first"],item["stop"])==bounds(index)
        assert item["catalogue_sha256"]==IDENTITY
        source.append({k:v for k,v in item.items() if k!="blocks"})
        for r in item["blocks"]:
            archive=dest/r["archive"]
            assert digest(archive)==r["gzip_sha256"] and archive.stat().st_size==r["gzip_bytes"]
            with gzip.open(archive,"rb") as data:
                assert hashlib.file_digest(data,"sha256").hexdigest()==r["raw_sha256"]
            allrows.append(r)
    previous=0
    with catalogue.open("rb") as f:
        for r in allrows:
            assert r["first"]==previous and r["profiles"]==r["stop"]-previous
            assert r["nodes"]==2*r["leaves"]-r["profiles"]
            assert hashlib.sha256(f.read(8*r["profiles"])).hexdigest()==r["catalogue_block"]
            previous=r["stop"]
        assert f.read(1)==b""
    assert previous==TOTAL
    result=dict(population=21,suffix_bound=19,profiles=TOTAL,catalogue_sha256=IDENTITY,
                original_checkpoint=meta,tail_sources=source,
                combined={k:sum(r[k] for r in allrows) for k in ("profiles","nodes","leaves","gzip_bytes")},
                blocks=len(allrows),exit_status=0,lean="pending")
    write(dest/"complete-21.json",result)
    print(json.dumps({k:result[k] for k in ("profiles","combined","blocks","catalogue_sha256","exit_status","lean")}),flush=True)

if __name__=="__main__":
    cmd=argparse.ArgumentParser()
    cmd.add_argument("mode",choices=("lane","join"));cmd.add_argument("catalogue",type=Path);cmd.add_argument("dest",type=Path)
    cmd.add_argument("--solver",type=Path);cmd.add_argument("--index",type=int)
    args=cmd.parse_args()
    if args.mode=="lane":stage(args.catalogue,args.solver,args.dest,args.index)
    else:join(args.catalogue,args.dest)
