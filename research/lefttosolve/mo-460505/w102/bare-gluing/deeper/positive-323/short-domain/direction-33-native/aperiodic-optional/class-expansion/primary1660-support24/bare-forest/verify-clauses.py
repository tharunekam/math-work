#!/usr/bin/env python3
"""Verify 25-join contradictions for bare specimen 323 in the original point coordinates."""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

N = 2187
def vector(n):
    values=[]
    for _ in range(7):
        n, digit=divmod(n,3);values.append(digit)
    assert n==0
    return values
def label(v):
    return sum((x%3)*3**j for j,x in enumerate(v))
def add(*xs):
    return label(map(sum,zip(*(vector(x) for x in xs))))
def neg(x):
    return label(-v for v in vector(x))
def axis(x,y):
    d=add(x,neg(y))
    return min(d,neg(d))
def families(d,t):
    z=add(t,neg(d))
    assert len({0,d,z})==3
    return sorted({axis(0,d),axis(d,z),axis(z,0)})
def initial_signs(c):
    assert c["rows"]==[[int(s) for s in r] for r in ["010000","000010","211222","001000","100000","011111","000000","000100","000001"]]
    assert c["phases"]==[2,2,0,2,0,1,0,0,1]
    assert ["".join(map(str,r)) for r in c["specification"]]==["018","238","458","678","027","147","367","587","034","154","274","684","046","136","286","576","053","123","463","783","065","185","245","375","071","261","351","481","082","172","342","562","160","250","380","470"]
    assignments={1:0}
    for triangle in c["specification"]:
        point=[]
        for i,r in enumerate(triangle):
            row=c["rows"][r];horizontal=int("".join(map(str,row)),3)
            point.append(3*horizontal+(c["phases"][r]+(i==2))%3)
        total=add(*point)
        for x,y in combinations(point,2):
            d=axis(x,y);assert assignments.get(d,total)==total;assignments[d]=total
    assert len(assignments)==109
    return assignments

def verify(packet):
    assert packet["specimen"]==323
    bare=initial_signs(packet["catalogue"]);signatures=[];count=Counter();joins=0
    for claim in packet["records"]:
        signs=bare.copy();ids=[]
        for d,t in claim["extra_signed_families"]:
            a=families(d,t);assert d==min(a)
            ids.append(N*d+t)
            for x in a:
                assert signs.get(x,t)==t
                signs[x]=t
        assert ids==sorted(set(ids))==claim["cells"]
        signatures.append(frozenset(ids));count[len(ids)]+=1
        if len(claim["seed"])!=3 or len(set(claim["seed"]))!=3:
            raise ValueError("triangle has repeated vertices")
        known=set(claim["seed"])
        for x,y,d,t,z in claim["joins"]:
            assert 0<=z<N and x!=y and x in known and y in known and z not in known
            assert axis(x,y)==d and signs[d]==t and add(x,y,z)==t
            known.add(z);joins+=1
        assert len(known)==28 and len(claim["joins"])==25
    assert all(not (a<=b or b<=a) for a,b in combinations(signatures,2))
    assert {int(k):v for k,v in packet["histogram"].items()}==dict(count)
    assert joins==packet["physical_join_count"]
    return {"specimen":323,"prescribed_signed_axes":len(bare),"clauses":len(signatures),
            "arity_counts":dict(sorted(count.items())),"verified_physical_joins":joins,
            "initial_points":3,"terminal_points":28}

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet",type=Path)
    args=parser.parse_args()
    print(json.dumps(verify(json.loads(args.packet.read_bytes())),sort_keys=True))
