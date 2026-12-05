#!/usr/bin/env python3
import concurrent.futures
import json
import os
from pathlib import Path
import re
import subprocess
import sys

def audit(i):
    dest=Path(__file__).resolve().parent
    with (dest/f"native-{i:02}.log").open("wb") as log, (dest/f"native-{i:02}.out").open("wb") as output:
        producer=subprocess.Popen(["node",str(dest/"middle_forced.cjs"),str(i),"64"],stdout=subprocess.PIPE,stderr=log)
        auditor=subprocess.Popen([str(dest/"order11_audit")],stdin=producer.stdout,stdout=output)
        producer.stdout.close()
        rc=auditor.wait()
        pc=producer.wait()
    if rc!=0 or pc!=0:
        raise RuntimeError(f"shard {i} failed: generator {pc}, auditor {rc}")
    lines=(dest/f"native-{i:02}.out").read_text()
    f=re.search(r"families (\d+) only_degree_two_candidates (\d+)",lines)
    hist=list(map(int,re.search(r"determinant_histogram (.*)",lines)[1].split()))
    exc=int(re.search(r"exceptions (\d+)",lines)[1])
    assert sum(hist[5:])==exc
    logtext=(dest/f"native-{i:02}.log").read_text()
    last=re.search(r"final (\d+) 64 candidate (\d+) accepted including interparent repetitions (\d+)",logtext)
    assert int(last[1])==i and int(last[3])==int(f[1])
    rec=dict(part=i,partitions=64,accepted=int(f[1]),tried=int(last[2]),only_double=int(f[2]),histogram=hist,exceptions=exc)
    (dest/f"native-{i:02}.json").write_text(json.dumps(rec,indent=2)+"\n")
    print("completed",i,"families",f[1],"exceptions",exc,flush=True)

if __name__=="__main__":
    with concurrent.futures.ThreadPoolExecutor(max_workers=int(os.environ.get("CENSUS_PARALLEL", "1"))) as ex:
        parts=map(int,sys.argv[1:]) if len(sys.argv)>1 else range(64)
        list(ex.map(audit,parts))
