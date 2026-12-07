"""Replay every guarded incompatibility by direct unsigned axes and signed mark membership."""
import csv
import functools
import itertools
import json
import struct
from collections import Counter
from pathlib import Path

def neg(x):
    result=0
    for i in range(7):
        trit=(x//3**i)%3
        result+=(3-trit)%3*3**i
    return result

def plus(x,y):
    n=0
    for i in range(7):n+=(x//3**i+y//3**i)%3*3**i
    return n

def rep(x):return min(x,neg(x))

@functools.lru_cache(maxsize=250000)
def other(x,y):
    return rep(plus(x,y)),rep(plus(x,neg(y)))

raw=list(struct.iter_unpack("<13H",Path("domain.u16").read_bytes()))
axis=[i for i in range(1,2187) if rep(i)==i]
native={}
for r in csv.DictReader(open("current-913-marks.tsv"),delimiter="\t"):
    if r["result"]!="rejected":
        native.setdefault(int(r["group"]),set()).add((int(r["host"]),int(r["quad"])))
anchors={913}
for f in ["D112-signed.txt","D112-compulsory-host.txt"]:
    for line in open(f):
        d,v=map(int,line.split())
        if v==0:anchors.add(d)

@functools.lru_cache(maxsize=None)
def geometry(h,q):
    ordered=[axis[i] for i in raw[h]]
    pos={a for i,a in enumerate(ordered) if q&(1<<i)}
    assert len(pos)==4
    return pos,set(ordered)-pos

@functools.lru_cache(maxsize=None)
def conflict(marks):
    hs={}
    short=set(anchors);ordinary=set()
    for h,q in marks:
        if h in hs:
            if hs[h]!=q:return "two markings on one host"
            continue
        p,n=geometry(h,q);hs[h]=q
        if p&ordinary or n&short:return "inconsistent short or ordinary"
        if n&ordinary:return "ordinary point on two hosts"
        short.update(p);ordinary.update(n)
    for a,b in itertools.combinations(sorted(short),2):
        x,y=other(a,b)
        if x in short or y in short:return "projective cap triple"
    return None

proof=json.load(open("guarded-native-conflicts-full.json"))
counts=Counter();guards=Counter();total=0
for clause in proof["clauses"]:
    chosen={tuple(v) for v in clause["guard_marks"]};witnesses=clause["witness"];g=clause["missing_group"]
    assert len(chosen)==len(clause["guard_marks"]) and len(witnesses)==len(native[g])
    assert not conflict(tuple(sorted(chosen)))
    assert {tuple(k) for k,items in witnesses}==native[g]
    for k,items in witnesses:
        parts={tuple(v) for v in items};assert parts<=chosen and len(parts) in (1,2)
        reason=conflict(tuple(sorted(parts|{tuple(k)})))
        assert reason,(g,k,parts)
        counts[reason]+=1;total+=1
    guards[len(chosen)]+=1
print(json.dumps({"clauses":len(proof["clauses"]),"alternatives":total,
                  "original_geometry_replay":dict(counts),"clause_widths":dict(sorted(guards.items()))},sort_keys=True))
