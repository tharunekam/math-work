"""Verify a signed singleton using listed physical line memberships and frozen incidence classes."""
from array import array
from hashlib import sha256
from pathlib import Path
import argparse
import json
import sys

N=2187
def plus(x,y):
    digits=[]
    for _ in range(7):
        digits.append((x%3+y%3)%3); x//=3; y//=3
    value=0
    for z in reversed(digits): value=3*value+z
    return value

def neg(x): return plus(x,x)
def axis(a,b):
    q=plus(a,neg(b))
    return min(q,neg(q))

def main():
    ap=argparse.ArgumentParser()
    for arg in ("flags","classes","signed","receipt"):ap.add_argument(arg,type=Path)
    a=ap.parse_args();packet=json.loads(a.receipt.read_text())
    flags=a.flags.read_bytes();raw=a.classes.read_bytes()
    assert sha256(flags).hexdigest()==packet["flags_sha256"]=="6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea"
    assert sha256(raw).hexdigest()==packet["classes_sha256"]=="ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93"
    ids=array("I");ids.frombytes(raw)
    if sys.byteorder!="little":ids.byteswap()
    assert len(ids)==len(flags)==3481*N
    preset={int(k):int(t) for k,t in map(str.split,a.signed.read_text().splitlines())}
    assert len(preset)==109
    base={}
    for k,v in zip(ids,flags):
        if v:
            assert base.setdefault(k,v)==v
    out=[]
    for case in packet["rows"]:
        assert "open" not in case
        d,t=case["assumption"];assert d==41
        signs=dict(preset)
        for q in [d,axis(d,t),axis(d,neg(t))]:assert signs.setdefault(q,t)==t
        parent={};truth={}
        def lookup(k):
            while k in parent:
                k=parent[k]
            return k
        assert ("endpoints" in case) != ("translated_planes" in case)
        for f,x,y,z,e,total in case["steps"]:
            assert 0<=f<3481 and len({x,y,z})==3 and all(0<=v<N for v in [x,y,z])
            assert axis(x,y)==e and signs[e]==total and plus(x,plus(y,z))==total
            anchor=lookup(ids[f*N+x])
            assert truth.get(anchor,base.get(anchor,0))&1, "unproved line incidence"
            a1,b1=lookup(ids[f*N+y]),lookup(ids[f*N+z])
            if a1!=b1:
                truth[a1]=truth.get(a1,base.get(a1,0))|truth.get(b1,base.get(b1,0))
                parent[b1]=a1
        if "endpoints" in case:
            begin,end=case["endpoints"];assert flags[begin]==1 and flags[end]==2
            assert lookup(ids[begin])==lookup(ids[end]), "opposite flags not identified"
        else:
            g=case["translated_planes"];L,R,s=g["left"],g["right"],g["translation"]
            assert 0<=L<3481 and 0<=R<3481 and 0<=s<N and (L!=R or s)
            def flag(f,x):
                k=lookup(ids[f*N+x]);return truth.get(k,base.get(k,0))
            def left(x):return flag(L,x)
            def right(x):return flag(R,plus(x,neg(s)))
            sh=g["shared"];assert len(set(sh))==len(sh) and all(0<=x<N and left(x)&1 and right(x)&1 for x in sh)
            if g["equality_reason"]=="four-shared":assert len(sh)==4
            else:
                assert g["equality_reason"]=="noncollinear" and len(sh)==3
                x,y,z=sh;hv=signs[axis(x,y)]
                assert hv!=plus(x,plus(y,z))
            reason,argument=g["contradiction"]
            if reason=="outside-left":assert left(argument)&2 and right(argument)&1
            elif reason=="outside-right":assert right(argument)&2 and left(argument)&1
            else:
                assert reason=="capacity" and len(set(argument))==len(argument)==28
                assert all(0<=x<N and (left(x)&1 or right(x)&1) for x in argument)
        out.append([d,t,len(case["steps"])])
    print(json.dumps({"verified":out,"physical_lines":sum(q[2] for q in out),
                      "receipt_sha256":sha256(a.receipt.read_bytes()).hexdigest()}))
if __name__=="__main__":main()
