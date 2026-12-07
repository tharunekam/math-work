"""Audit a positive unpointed native selection in original seven-coordinate vectors."""
import argparse
import csv
import hashlib
import itertools
import json
from pathlib import Path
import struct


def operation(a,b,sign):
    return sum(((a//3**i%3+sign*(b//3**i%3))%3)*3**i for i in range(7))


def canonical(a):
    return min(a, operation(0,a,-1))


def main():
    p=argparse.ArgumentParser()
    for name in ("domain","marks","signed","fixed","witness","output"):
        p.add_argument(name,type=Path)
    p.add_argument("--seed",type=int,required=True)
    a=p.parse_args();rows=a.witness.read_text().splitlines()
    base,step,expected=map(int,rows[0].split())
    witnesses=[tuple(map(int,row.split())) for row in rows[1:]]
    picks=set(witnesses)
    assert len(picks)==len(witnesses)==len({h for h,q in picks})
    groups={}
    for row in csv.DictReader(a.marks.open(),delimiter="\t"):
        mark=int(row["host"]),int(row["quad"])
        if mark in picks:
            g=int(row["group"])
            assert g not in groups
            groups[g]=mark
    assert set(groups.values())==picks and len(groups)==expected
    geom=list(struct.iter_unpack("<13H",a.domain.read_bytes()))
    assert hashlib.sha256(a.domain.read_bytes()).hexdigest()=="1d691ddb670f3b013c3b93e325521356618cb10dbd1d65590210df6b94514055"
    assert hashlib.sha256(a.marks.read_bytes()).hexdigest()=="e3c6799c5f36a1f210a0b28d126a0cd1a6f08a686e38fd98ac48ac7551f41c3f"
    axes=[i for i in range(1,2187) if canonical(i)==i]
    short=set()
    for f in (a.signed,a.fixed):
        for row in f.read_text().splitlines():
            v,s=map(int,row.split())
            if s==0:short.add(v)
    ordinary=set();planes={};physical=[]
    for h,q in sorted(picks):
        points=[axes[i] for i in geom[h]]
        P=set(points)
        marked={a for i,a in enumerate(points) if q>>i&1}
        assert len(P)==13 and len(marked)==4
        for x,y in itertools.combinations(points,2):
            assert {canonical(operation(x,y,1)),canonical(operation(x,y,-1))} <= P
        long=P-marked
        assert ordinary.isdisjoint(long)
        ordinary.update(long);short.update(marked);planes[h]=P
        physical.append({"host":h,"quad":q,"axes":points,"marked":sorted(marked)})
    assert ordinary.isdisjoint(short)
    for A,B in itertools.combinations(planes.values(),2):
        assert len(A&B)<=1 and A&B<=short
    for x,y in itertools.combinations(short,2):
        assert not {canonical(operation(x,y,1)),canonical(operation(x,y,-1))}&short
    pairs=lambda n:n*(n-1)//2
    certificate={"sample":323,"condition":"D112=1637, no extra pivot or weight hypothesis",
        "seed":a.seed,"initial_positive_case":base,"search_step":step,"covered_groups":len(groups),
        "group_marking":dict(sorted(groups.items())),"native_marked_planes":physical,
        "short_axes":sorted(short),"ordinary_axes":sorted(ordinary),"proof_counts":{
            "short_pairs":pairs(len(short)),"plane_intersection_pairs":pairs(len(planes)),
            "line_closure_point_pairs":len(planes)*pairs(13),"distinct_short":len(short),
            "distinct_ordinary":len(ordinary),"planes":len(planes)},
        "status":"partial native packing"}
    a.output.write_text(json.dumps(certificate,indent=2)+"\n")
    print(expected,certificate["proof_counts"])


if __name__=="__main__":main()
