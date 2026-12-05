"""Reconstruct all suffix capacities using only earlier independently proved widths."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
build=Path(sys.argv[1]).resolve()
prior=Path(sys.argv[2]).resolve()
upto=int(sys.argv[3])
assert 1<=upto<=45
spec=importlib.util.spec_from_file_location("pinned",HERE.parent/"extrema"/"check.py")
stock=importlib.util.module_from_spec(spec)
spec.loader.exec_module(stock)
build.mkdir(parents=True,exist_ok=True)


def restore(name):
    if (build/(name+".olean")).exists():
        return
    rel,sha=stock.BASE[name]
    data=(prior/rel).read_bytes()
    assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==sha
    path=build/(name+".lean")
    path.write_bytes(data)
    for dep in stock.imports(path):
        if dep!="Std":
            restore(dep)
    stock.kernel(build,name)


restore("SpanBounds")
shutil.copyfile(HERE/"CappedSearch.lean",build/"CappedSearch.lean")
stock.kernel(build,"CappedSearch")
plan=json.loads((HERE/"maxima-through-45.json").read_bytes())
caps=plan["caps"]
for n in range(1,upto+1):
    prev="CappedSearch" if n==1 else f"Cap{n-1:02}"
    value="FourTermInterval.Capped.first" if n==1 else f"Cap{n-1:02}.all"
    values=caps[:n+1]
    c=caps[n]
    same=c==caps[n-1]
    proof=(f"upper {value} (by decide +kernel)" if same else
           f"next {value} (by decide +kernel)")
    text=(f"import {prev}\n\nnamespace FourTermInterval.Capped\n"
          "set_option maxHeartbeats 0\nset_option maxRecDepth 65536\n\n"
          f"namespace Cap{n:02}\n\ntheorem upper_bound (s : Nat → Bool) (h : Free s {n}) : count s 0 {n} ≤ {c} :=\n"
          f"  {proof} s h\n\n"
          f"theorem all : CapsValid {values} := extend {value} upper_bound\n\n"
          f"end Cap{n:02}\nend FourTermInterval.Capped\n")
    (build/f"Cap{n:02}.lean").write_text(text)
    stock.kernel(build,f"Cap{n:02}")
    print(json.dumps({"completed_width":n,"bound":c}),flush=True)
decls=[("CappedSearch","FourTermInterval.Capped."+d) for d in ("complete","first","extend","bound_sound","upper","next")]
decls += [(f"Cap{upto:02}",f"FourTermInterval.Capped.Cap{upto:02}.all")]
exports=stock.audit(build,"AuditCaps",decls)
receipt=dict(worker=os.environ["GITHUB_SHA"],through=upto,caps=caps[:upto+1],exports=exports,exit_status=0)
(build/"caps-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt,indent=2))
