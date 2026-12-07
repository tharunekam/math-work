"""Verify stripped cross-plane signed conjunctions directly on the original physical flags."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
import argparse,array,collections,json,sys
N=2187
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ("proof","geometry","bare_dir","raw_classes","signed109"):p.add_argument(n,type=Path)
    a=p.parse_args();geo=SourceFileLoader("g",str(a.geometry/"verify-short-companion-pairs.py")).load_module()
    data=json.loads(a.proof.read_bytes());flags=(a.geometry/"physical-1352-saturated.u8").read_bytes();raw=a.raw_classes.read_bytes()
    assert geo.digest(raw)==data["qualified_classes_sha256"]=="76ebfc25d49f67978013a77db9b5e7d4541c1d9038ec93eda69abd203929efa4"
    assert geo.digest(flags)==data["qualified_physical_sha256"]=="155cedd988dac3abf156017a33bb0b325e9c3ec94fe4a48b4015e234eb3198e9"
    labs=array.array("I");labs.frombytes(raw)
    if sys.byteorder!="little":labs.byteswap()
    known=dict(tuple(map(int,l.split())) for l in a.signed109.read_bytes().splitlines())
    assert len(known)==119 and known[393]==1865
    stats=collections.Counter()
    for q in data["conditional_signed_clauses"]:
        facts=dict(known);ks=q["literals"];assert ks==sorted(set(ks)) and ks
        for k in ks:
            for d,t in geo.signs(k).items():assert d not in facts;facts[d]=t
        physical={1:set(q["positive_seeds"]),2:set(q["exterior_seeds"])}
        assert all(0<=p<len(flags) and flags[p]==s for s,pts in physical.items() for p in pts)
        used=set()
        for op,s,*arg in q["operations"]:
            assert s in (1,2)
            if op=="class":
                src,b=arg;assert src in physical[s] and labs[src]==labs[b]
            else:
                assert op=="line";x,y,b,k=arg
                assert x//N==y//N==b//N and len({x,y,b})==3 and x in physical[1] and y in physical[s]
                t=k%N;vx,vy,vz=x%N,y%N,b%N
                assert geo.add(geo.add(vx,vy),vz)==t
                directions={geo.ax(vx,vy),geo.ax(vx,vz),geo.ax(vy,vz)}
                assert k==min(directions)*N+t and all(facts.get(d)==t for d in directions)
                if k in ks:used.add(k)
            physical[s].add(b);stats[op]+=1
        assert used==set(ks)
        t,*arg=q["terminal"]
        if t=="opposite":
            x,=arg;assert x in physical[1]&physical[2]
        else:
            assert t=="capacity";m,vs=arg;assert len(set(vs))==28 and set(vs)<=physical[1] and all(v//N==m for v in vs)
        stats[t]+=1
    print(dict(stats))
if __name__=="__main__":main()
