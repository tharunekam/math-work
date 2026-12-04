"""Generate isolated kernel certificates and join their contiguous index intervals."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import argparse, time, subprocess, json, hashlib, os

parser = argparse.ArgumentParser()
parser.add_argument("--jobs",type=int,default=2)
parser.add_argument("--count",type=int,default=14536)
parser.add_argument("--batch",type=int,default=32)
parser.add_argument("--group",type=int,default=8)
cfg=parser.parse_args()
root=Path(__file__).resolve().parent
os.chdir(root)

def combine(items):
    if len(items)==1: return items[0]
    mid=len(items)//2
    i,n,p=combine(items[:mid])
    j,m,q=combine(items[mid:])
    assert j==i+n
    return i,n+m,f"(joined {n} {m} {i} {p} {q})"

def compile_module(name, body):
    path=Path(name+'.lean')
    src=body.encode()
    receipt=Path(name+'.json')
    if receipt.exists() and Path(name+'.olean').exists():
        data=json.loads(receipt.read_text())
        if data['source_sha256']==hashlib.sha256(src).hexdigest() and data['exit_code']==0:
            return data
    path.write_bytes(src)
    p=subprocess.run(['python', 'measure.py', path.name],capture_output=True,text=True)
    if p.returncode:
        raise RuntimeError(f"{name} failed {p.returncode}: {Path(name+'.log').read_text()[:1000]}")
    return json.loads(receipt.read_text())

leaves=[(i,min(cfg.batch,cfg.count-i),f"r{i}") for i in range(0,cfg.count,cfg.batch)]
groups=[]
header='set_option maxRecDepth 100000\nset_option maxHeartbeats 50000000\nnamespace W40PackedValidate\n'
for first in range(0,len(leaves),cfg.group):
    group=leaves[first:first+cfg.group]
    i,n,p=combine(group)
    name=f"Group{i}"
    body='import Join\n'+header+''.join(f"theorem {nm} : range {width} {start} = true := by decide +kernel\n" for start,width,nm in group)
    body+=f"theorem k{i} : range {n} {i} = true := {p}\nend W40PackedValidate\n#print axioms W40PackedValidate.k{i}\n"
    groups.append((i,n,name,body))
start=time.monotonic()
def check(g):
    i,n,name,body=g
    d=compile_module(name,body)
    print(f"{i:5}..{i+n:5} {d['elapsed_sec']} s {d['peak_RSS_KiB']} KiB",flush=True)
    return d
with ThreadPoolExecutor(max_workers=cfg.jobs) as ex: receipts=list(ex.map(check,groups))
i,n,p=combine([(i,n,f"k{i}") for i,n,_,_ in groups])
body=''.join(f"import {name}\n" for _,_,name,_ in groups)+header+f"theorem full : range W40Data.count 0 = true := {p}\nend W40PackedValidate\n#print axioms W40PackedValidate.full\n"
full=compile_module("Complete",body)
report={"rows":n,"batch":cfg.batch,"source_prerequisites":{f:hashlib.sha256(Path(f).read_bytes()).hexdigest() for f in ['PV.lean','Join.lean',os.environ.get('W40_CONDITIONAL_SOURCE','/tmp/w40data/ConditionalDirect.lean')]},"elapsed_sec":time.monotonic()-start,"certificates":receipts,"result":full,"final_stdout":Path("Complete.log").read_text()}
Path("all-kernel.json").write_text(json.dumps(report,indent=2)+'\n')
print("Full theorem proved",flush=True)
