"""Recompute the signed-line projection after the completed local native-19 census.

Run in the research staging directory with arguments ROSTER.json PAIR_ARCHIVES_DIR
CONDITIONAL1575739.bin. This raw input is the earlier 15,577-binary projection.
The two fixed sets below are nonshort in every signed row of their mandatory mark.
"""
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import sys

N=2187
def add(a,b):
    value=0
    for j in range(7):
        a,x=divmod(a,3); b,y=divmod(b,3)
        value+=(x+y)%3*3**j
    return value
opp=[add(i,i) for i in range(N)]
rep=[min(i,j) for i,j in enumerate(opp)]
def arms(d,t):return {d,rep[add(d,t)],rep[add(d,opp[t])]}
def main():
    roster, folder, prior = map(Path,sys.argv[1:])
    tables=json.loads(roster.read_bytes())["native_tables"]
    entries=[]
    for start in range(0,1201,100):
        entries += json.loads((folder/f"direct-{start:04}.json").read_bytes())["records"]
    assert len(entries)==1201
    eligible=[r for r in entries if r["record"]["status"]=="no_direct_contradiction"]
    assert len(eligible)==718
    removed=set([132,138,134,160,80,159,93,97,141,72,118,191,91,126,127,165,183,190,73,76,96,105,119,184,104,106,157,74])
    live=[r for r in eligible if r["world"] not in removed]
    assert len(live)==492 and len(set(r["world"] for r in live))==31
    z=bytearray(prior.read_bytes())
    assert sha256(z).hexdigest()=="fe33ed14f054ff325132db4837e4a1768179d9a9b0c343353beaaf5f0a32448c"
    def mark(d,t):
        total=0
        for a in arms(d,t):
            i=a*N+t;byte,bit=divmod(i,8)
            if not z[byte] & (1<<bit):
                z[byte]|=1<<bit
                total+=1
        return total
    for d,t in [[1385,63],[109,299],[915,263],[915,496],[281,832],[281,2166],[281,1364],[281,1036],[868,514],[973,63]]:
        assert mark(d,t)==3
    assert sha256(z).hexdigest()=="05be248d498d06105f09901ef9651523bc2c5b2e3ea04f2dd8a17453a42a06dd"
    delta=[]
    for support,slot,C in [(19,2,{35,89,112,135}),(24,1,{45,263,281,299})]:
        names={r["keys"][slot] for r in live}
        assert all(all(dict(tables[k]).get(d,0)!=0 for d in C) for k in names)
        allowed={tuple(pair) for k in names for pair in tables[k]}
        lines={tuple(sorted({u,v,rep[add(u,v)],rep[add(u,opp[v])]})) for u in C for v in set(rep)-{0,u}}
        assert len(lines)==1453 and all(len(s)==4 for s in lines)
        for L in sorted(lines):
            for h in L:
                axes=set(L)-{h}
                for t in (h,opp[h]):
                    if any((d,t) in allowed for d in axes):continue
                    d=min(axes)
                    n=mark(d,t)
                    if n:
                        assert n==3
                        delta.append((support,d,t))
    assert len(delta)==32 and sum(b.bit_count() for b in z)==1575865
    assert sha256(z).hexdigest()=="72c1f273172950f9c4b8e46759640f37f2cab606d1fc0d6307399a1452aa0539"
    print(json.dumps({"complete_local_worlds":len(removed),"remaining_worlds":31,
         "remaining_pairs":len(live),"added_long_orbits":len(delta),"added_signed_cells":96,
         "total_signed_cells":1575865,"sha256":sha256(z).hexdigest(),"new":sorted(delta)},sort_keys=True))

if __name__=="__main__":main()
