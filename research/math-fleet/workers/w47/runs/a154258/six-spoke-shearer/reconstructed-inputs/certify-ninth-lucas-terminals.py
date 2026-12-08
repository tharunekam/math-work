"""Certify the last factors of two independently reconstructed primitive Lucas values."""
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import sys

d=Path(__file__).resolve().parent
spec=spec_from_file_location("ecpp",d/"certify-1119-elliptic.py")
ecpp=module_from_spec(spec)
spec.loader.exec_module(ecpp)

def fib(n):
    if n==0:return 0,1
    a,b=fib(n//2)
    c=a*(2*b-a);e=a*a+b*b
    return (e,c+e) if n%2 else (c,e)

def primitive_factors(S):
    up=down=1
    for mask in range(1<<len(S)):
        index=1
        for j,p in enumerate(S):
            if mask&(1<<j):index*=p
        f,g=fib(index)
        if (len(S)-mask.bit_count())%2:down*=2*g-f
        else:up*=2*g-f
    assert up%down==0
    return up//down

index=int(sys.argv[1])
assert index in (3367,4403)
group=next(g for g in json.loads((d/"nine-lucas-table-triples.json").read_text())["groups"] if g["index"]==index and g["mode"]==1)
subject=int(group["terminal"])
value=subject
for p in group["candidates"]:value*=int(p)
assert value==primitive_factors(group["S"])
assert group["terminal_label"]=="P"+str(len(str(subject)))
Path("receipt").mkdir(exist_ok=True)
raw=ecpp.gp_suffix(subject)
links,leaf,lucas=ecpp.verify_pari_suffix(raw,subject)
doc={"index":index,"prime":str(subject),"leaf":str(leaf),"links":links,"lucas_leaf_certificate":lucas,"source":"https://mersennus.net/fibonacci/lucas.txt"}
Path("receipt/elliptic-primitive-"+str(index)+".json").write_text(json.dumps(doc,separators=(",",":"))+"\n")
print(json.dumps({"index":index,"digits":len(str(subject)),"elliptic_links":len(links),"lucas_nodes":len(lucas),"leaf":str(leaf),"verdict":"prime"}),flush=True)
