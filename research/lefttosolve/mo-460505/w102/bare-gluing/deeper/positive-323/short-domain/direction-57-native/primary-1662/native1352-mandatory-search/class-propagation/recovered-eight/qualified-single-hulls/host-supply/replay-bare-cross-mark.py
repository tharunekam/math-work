"""Verify stripped cross-plane signed conjunctions directly on the original physical flags."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
import argparse,array,collections,json,sys
N=2187
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ("proof","geometry","bare_dir","raw_classes","signed109"):p.add_argument(n,type=Path)
    a=p.parse_args();geo=SourceFileLoader("g",str(a.geometry/"verify-short-companion-pairs.py")).load_module()
    data=json.loads(a.proof.read_bytes());flags=geo.bare(a.bare_dir);raw=a.raw_classes.read_bytes()
    assert geo.digest(raw)==data["bare_classes_sha256"]=="00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981"
    assert geo.digest(flags)==data["bare_physical_sha256"]=="6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea"
    labs=array.array("I");labs.frombytes(raw)
    if sys.byteorder!="little":labs.byteswap()
    known=dict(tuple(map(int,l.split())) for l in a.signed109.read_bytes().splitlines())
    assert len(known)==109 and geo.digest(a.signed109.read_bytes())=="797a5b8dc1c18e8e1ac22ce166a7af2da9c6c9d0099c206edc2f0452c1c02635"
    stats=collections.Counter()
    for q in data["unconditional_signed_clauses"]:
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
