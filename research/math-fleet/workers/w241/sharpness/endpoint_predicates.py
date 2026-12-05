"""Measure possible two-way splits on the endpoint-chain predicates of the fixed H2 formula."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import base64
import gzip
import json
import re
import subprocess
import sys
w=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(w/"cert"))
from geometric_cnf import instance
variables,rows=instance()
base=(f"p cnf {len(variables)} {len(rows)+1}\n"+"".join(" ".join(map(str,v))+" 0\n" for _,v in rows)).encode()
def measure(i):
    results=[]
    for bit in (False,True):
        unit=i if bit else -i
        p=subprocess.run([sys.argv[1],"--plain","--stabilizeonly","--no-chrono","-c","4400"],
                         input=base+f"{unit} 0\n".encode(),capture_output=True,timeout=100)
        if p.returncode not in (0,20): raise ValueError((i,bit,p.returncode))
        hits=re.search(rb"^c conflicts:\s+(\d+)",p.stdout,re.M)
        results.append((int(hits[1]) if hits else 0) if p.returncode==20 else None)
        if results[-1] is None:break
    return {"predicate":variables[i-1],"negative_positive_conflicts":results}
with ThreadPoolExecutor(max_workers=2) as p:
    data=list(p.map(measure,range(561,1041)))
both=[d for d in data if len(d["negative_positive_conflicts"])==2 and d["negative_positive_conflicts"][1] is not None]
packed=gzip.compress(json.dumps(data,separators=(",",":")).encode(),mtime=0)
print("both",json.dumps(both))
Path(sys.argv[2]).write_bytes(packed)
