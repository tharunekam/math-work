"""Independently reconstruct every genuinely new post-gluing signed exclusion."""
from collections import defaultdict
from pathlib import Path
import hashlib
import importlib.util
import itertools
import json
import struct
import sys
def local(name):
    path=Path(__file__).with_name(name+".py")
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);return module
g=local("verify-glued-planes")
N=g.N

def solve(w,inp,t):
    check=g.Checker(inp,t,False)
    for e in struct.iter_unpack("<6H",(w/f"trace-{t}.bin").read_bytes()):check.line(e)
    assert not check.terminal
    def labels():
        flags=bytearray(inp.base)
        for k in itertools.chain(check.parents,check.witness): flags[k]=check.value(k)
        return flags
    old=labels()
    for l in (w/f"new-glue-{t}.txt").read_text().splitlines():
        tag,*args=l.split();assert tag=="P"
        check.plane(list(map(int,args)));assert not check.terminal
    new=labels()
    rows=[[] for _ in range(g.F)];ext=[[] for _ in range(g.F)]
    for c,k in enumerate(inp.ids):
        if old[k]==1: rows[c//N].append(c%N)
        if new[k]!=old[k]:
            assert old[k]==0 and new[k]==2
            ext[c//N].append(c%N)
    baseline=(w/"forbidden.raw").read_bytes()
    def bit(a,s):
        k=a*N+s;return bool(baseline[k//8]&(1<<(k%8)))
    def family(x,y,z):
        return tuple(sorted(set((g.axis(x,y),g.axis(x,z),g.axis(y,z)))))
    index=[[] for _ in range(N)];candidates={}
    for f,points in enumerate(rows):
        for x,y in itertools.combinations(points,2):
            d=g.axis(x,y);xy=g.add(x,y)
            index[d].append((f,x,y,xy))
            for z in ext[f]:
                s=g.add(xy,z);ds=family(x,y,z)
                if (ds,s) not in candidates and not all(bit(a,s) for a in ds):
                    candidates[ds,s]=(f,x,y,z)
    def known(ds,s):
        for a in ds:
            for f,x,y,xy in index[a]:
                z=g.sub(s,xy)
                if z!=x and z!=y and old[inp.ids[f*N+z]]==2:return True
        return False
    result=bytearray(len(baseline));pruned=[];samples=[]
    for (ds,s),witness in sorted(candidates.items()):
        if known(ds,s):continue
        for a in ds:
            if not bit(a,s):
                k=a*N+s;result[k//8]|=1<<(k%8)
        if 0 not in ds and all(a not in check.sign or check.sign[a]==s for a in ds) and not any(bit(a,s) for a in ds):
            pruned.append([list(ds),s,list(witness)])
    observed=(w/f"projected-new-{t}.bin").read_bytes()
    assert result==observed
    obj={"assumption":[41,t],"new_exteriors":sum(map(len,ext)),"all_new_signed_cells":sum(x.bit_count() for x in result),"effective_families":pruned,"sha256_delta":hashlib.sha256(result).hexdigest()}
    target=w/f"geometry-new-signed-{t}.json"
    target.write_text(json.dumps(obj,separators=(",",":"))+"\n")
    print(t,"new physical exteriors",obj["new_exteriors"],"new cells",obj["all_new_signed_cells"],"viable signed families",len(pruned),"sha256",obj["sha256_delta"],flush=True)
if __name__=="__main__":
    w=Path(sys.argv[1]);inp=g.Physical(w)
    for t in map(int,sys.argv[2:]):solve(w,inp,t)
