#!/usr/bin/env python3
"""Build one deterministic shard. A failed row never invalidates other row capsules."""
import os, sys, time, traceback
from pathlib import Path
from common import *
import gen

def main():
    packet,shared,out=map(lambda x:Path(x).resolve(),sys.argv[1:4]); ix=int(sys.argv[4])
    data=rows(packet/"affine-6286.json"); chosen=plan(data)[ix]; key=core_id(packet)
    sharedmods=base_modules(shared,key); out.mkdir(exist_ok=True,parents=True)
    status={"run":os.environ["GITHUB_RUN_ID"],"head":os.environ["GITHUB_SHA"],"shard":ix,"core":key,"chosen":chosen,"completed":[],"failed":[]}
    write_json(out/"shard.json",status)
    start=time.monotonic()
    for i in chosen:
        if time.monotonic()-start>2850: print("bounded shard checkpoint",flush=True);break
        rd=out/f"row{i:03d}"; src=rd/"sources"; rd.mkdir(parents=True,exist_ok=True)
        try:
            rec=data[i-1]; gs=src/"generation.json"; stamp=rd/"generator.json"
            recipe={"source":digest(Path(gen.__file__)),"row":row_signature(rec)}
            prev=read(gs) if gs.is_file() and stamp.is_file() and read(stamp)==recipe else None
            if prev and any(not (src/f).is_file() or digest(src/f)!=v["sha256"] for f,v in prev["files"].items()): prev=None
            if prev: generated=prev
            else:
                generated=gen.build(rec,src); write_json(stamp,recipe)
            specs=row_specs(rec)
            if set(generated["files"])!={m+".lean" for m,_,_ in specs}: raise ValueError("generated module coverage")
            k=int(rec["q"]); ops=k.bit_length()+k.bit_count()-3
            if generated["inverse_checks"]!=ops: raise ValueError("unexpected inverse total")
            built=dict(sharedmods)
            for m,names,deps in specs:
                srcfile=module_path(src,m,".lean"); bind=sig(key,*(built[d] for d in deps))
                built[m]=compile_module(m,srcfile,rd/"bin",names,bind)
            write_json(rd/"row.json",{"complete":True,"row":i,"row_hash":recipe["row"],"core":key,"generator_sha256":recipe["source"],"inverse_checks":ops,"proof":specs[-1][0],"generation_sha256":digest(gs),"source_bytes":sum(v["bytes"] for v in generated["files"].values())})
            status["completed"].append(i); print("ROW_DONE",i,ops,flush=True)
        except Exception as e:
            status["failed"].append(i); print("ROW_ERROR",i,repr(e),flush=True)
            traceback.print_exc(); (rd/"row.json").unlink(missing_ok=True)
        write_json(out/"shard.json",status)
        if len(status["failed"])>=3: print("three row errors, preserving earlier work",flush=True);break
    status["complete"]=status["completed"]==chosen and not status["failed"];status["wall_s"]=round(time.monotonic()-start,3)
    write_json(out/"shard.json",status)
    if not status["complete"]: raise SystemExit("shard incomplete")
if __name__=="__main__": main()
