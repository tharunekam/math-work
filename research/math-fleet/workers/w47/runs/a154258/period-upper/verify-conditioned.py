"""Independently verify simultaneous fiber bounds over compatible base index classes."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path
import json

def peak_by_class(p, period, stride, B, parity):
    g = gcd(period,stride)
    h = gcd(g,B)
    a,b=0,1
    fib=[]
    for _ in range(period):
        fib.append(a)
        a,b=b,(a+b)%p
    assert (a,b)==(0,1)
    square=[v*v%p for v in fib]
    bounds=[[0 for _ in range(h)] for _ in range(h)]
    for i in range(g):
        for j in range(g):
            if g%3==0 and not eligible(i,j,parity):continue
            counts=Counter((u+v)%p for u in fib[i::g] for v in square[j::g])
            x,y=i%h,j%h
            bounds[x][y]=max(bounds[x][y],max(counts.values()))
    return h,bounds

def eligible(i,j,parity):
    s,t=i%3!=0,j%3!=0
    return (s or t) and (int(s)+int(t))%2!=parity

def verify(first,extra):
    parity=first["parity"]
    table=json.loads((Path(args.initial).parent/first["table"]).read_text())
    active={int(p):period for p,period in table["periods"] if p in first["core"]}
    assert len(active)==extra["original"] and extra["parity"]==parity
    for L in extra["layers"]:
        group={p:t for p,t in active.items() if t%(L["q"]**L["j"])==0}
        other={p:t for p,t in active.items() if p not in group}
        stride=lcm(6,*other.values())
        assert int(L["stride"])==stride and set(group)=={int(t["p"]) for t in L["parts"]}
        B=L["B"]
        assert B%3==0 and stride%B==0
        parts=[]
        for row in L["parts"]:
            p,period=int(row["p"]),row["t"]
            assert group[p]==period
            g=gcd(period,stride)
            den=(period//g)**2
            assert (g,den)==(row["g"],row["d"])
            h,bounds=peak_by_class(p,period,stride,B,parity)
            parts.append((den,h,bounds))
        maximum=max(sum((Fraction(a[i%h][j%h],d) for d,h,a in parts),Fraction(0))
                    for i in range(B) for j in range(B) if eligible(i,j,parity))
        assert maximum==Fraction(L["cap"],L["scale"]) and maximum<1
        active=other
    assert active=={int(p):t for p,t in extra["core"]}
    return {"parity":parity,"input_core":len(first["core"]),"output_core":len(active),
            "conditioned_layers":len(extra["layers"]),"all_compatible_fiber_bounds_valid":True}

parser=ArgumentParser(description=__doc__)
parser.add_argument("initial",type=Path)
parser.add_argument("conditioned",type=Path)
args=parser.parse_args()
print(json.dumps(verify(json.loads(args.initial.read_text()),json.loads(args.conditioned.read_text()))))
