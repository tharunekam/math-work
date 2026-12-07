"""Replay and deletion-test an ambient signed-clause certificate using the frozen physical ledger."""
from array import array
from hashlib import sha256
from pathlib import Path
import json
import sys
N=2187
def plus(a,b):return sum(((a//3**i+b//3**i)%3)*3**i for i in range(7))
def neg(a):return plus(a,a)
def axis(x,y):
    a=plus(x,neg(y));return min(a,neg(a))
def main():
    work=Path(sys.argv[1]);doc=json.loads(Path(sys.argv[2]).read_text())
    flags=(work/'physical-6118.bin').read_bytes();raw=(work/'export.groups').read_bytes()
    assert sha256(flags).hexdigest()==doc['source_flags_sha256'] and sha256(raw).hexdigest()==doc['source_classes_sha256']
    ids=array('I');ids.frombytes(raw)
    if sys.byteorder!='little':ids.byteswap()
    required={};sources=dict()
    for d,t in doc['clauses']:
        for k in {d,axis(0,plus(d,t)),axis(d,t)}:assert required.setdefault(k,t)==t
    edges=[]
    for f,x,y,z,d,t in doc['steps']:
        assert len({x,y,z})==3 and flags[f*N+x]==1
        assert axis(x,y)==d and plus(x,plus(y,z))==t
        assert all(required[k]==t for k in [axis(x,y),axis(x,z),axis(y,z)])
        edges.append((ids[f*N+y],ids[f*N+z]))
    assert set(map(tuple,doc['clauses']))=={(r[4],r[5]) for r in doc['steps']}
    used=set(sum(([a,b] for a,b in edges),[]))
    values={i:0 for i in used}
    for i,f in zip(ids,flags):
        if f and i in values:values[i]|=f
    assert 3 not in values.values()
    def conflict(mask):
        adj={k:set() for k in used}
        for i,(a,b) in enumerate(edges):
            if mask>>i&1:adj[a].add(b);adj[b].add(a)
        seen=set()
        for k in used:
            if k in seen:continue
            state=0;q=[k]
            while q:
                v=q.pop()
                if v in seen:continue
                seen.add(v);state|=values[v];q+=list(adj[v]-seen)
            if state==3:return True
        return False
    n=len(edges);assert n<=16
    bad=[m for m in range(1<<n) if conflict(m)]
    assert bad==[(1<<n)-1],"certificate contains redundant joins or does not conflict"
    print('verified',n,'anchored signed line joins;',2**n,'edge subsets; unique contradictory subset',bad[0],'required signed cells',doc['clauses'],flush=True)
if __name__=='__main__':main()
