"""Find a jointly consistent selection across all 37 obligatory native host orbits."""
import argparse
import collections
import csv
import hashlib
import itertools
import json
import struct
from pathlib import Path


def neg(x):
    return sum((-(x // (3**i) % 3) % 3) * 3**i for i in range(7))


def root(x):
    return min(x, neg(x))


roots = [x for x in range(1,2187) if root(x) == x]
projective = {x:i for i,x in enumerate(roots)}
coordinates = [tuple(x//(3**j)%3 for j in range(7)) for x in roots]


def other_points(i,j):
    a,b=coordinates[i],coordinates[j]
    values=[sum(((x+sgn*y)%3)*3**k for k,(x,y) in enumerate(zip(a,b))) for sgn in (1,-1)]
    return tuple(projective[root(v)] for v in values)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load_inputs(args):
    data=Path(args.domain).read_bytes()
    assert sha(data)=="1d691ddb670f3b013c3b93e325521356618cb10dbd1d65590210df6b94514055"
    geom=list(struct.iter_unpack("<13H",data))
    qualified=collections.defaultdict(set)
    for r in csv.DictReader(open(args.marks),delimiter="\t"):
        assert int(r["pivot"])==args.pivot
        if r["result"] in ("witness","unknown"):
            qualified[int(r["group"])].add((int(r["host"]),int(r["quad"])))
        else:
            assert r["result"]=="rejected"
    assert len(qualified)==37
    anchors={args.pivot}
    for source in (args.signed,args.forced):
        for row in Path(source).read_text().splitlines():
            x,v=map(int,row.split())
            if v==0: anchors.add(x)
    return geom,qualified,{projective[x] for x in anchors}


def encode(args):
    geom,groups,anchors=load_inputs(args)
    requested = set(sorted(groups,key=lambda g:(len(groups[g]),g))[:args.cover])
    marks=sorted(set.union(*(groups[g] for g in sorted(requested))))
    hosts=sorted({h for h,q in marks})
    hvar={h:1094+i for i,h in enumerate(hosts)}
    mvar={m:1094+len(hosts)+i for i,m in enumerate(marks)}
    seen=collections.defaultdict(list)
    clauses=[]
    for group,values in sorted(groups.items()):
        if group in requested: clauses.append([mvar[m] for m in sorted(values)])
    for a in sorted(anchors): clauses.append([a+1])
    for h,q in marks:
        assert q.bit_count()==4
        v=mvar[h,q]
        seen[h].append(v)
        clauses.append([-v,hvar[h]])
        for k,a in enumerate(geom[h]):
            clauses.append([-v,(a+1) if q & (1<<k) else -(a+1)])
    for h in hosts: clauses.append([-hvar[h],*seen[h]])
    host_points={h:set(geom[h]) for h in hosts}
    for h,k in itertools.combinations(hosts,2):
        intersection=host_points[h] & host_points[k]
        if len(intersection)>1: clauses.append([-hvar[h],-hvar[k]])
        elif intersection: clauses.append([-hvar[h],-hvar[k],next(iter(intersection))+1])
    possible=sorted(anchors | {a for h,q in marks for k,a in enumerate(geom[h]) if q>>k&1})
    pset=set(possible)
    # Every forbidden triple is generated just by its two least projective indices.
    for a,b in itertools.combinations(possible,2):
        for c in other_points(a,b):
            if c>b and c in pset: clauses.append([-(a+1),-(b+1),-(c+1)])
    with open(args.cnf,"w") as out:
        out.write(f"p cnf {max(mvar.values())} {len(clauses)}\n")
        for cl in clauses: out.write(" ".join(map(str,cl))+" 0\n")
    return geom,groups,anchors,mvar


def verify(args):
    geom,groups,anchors,mvar=encode(args)
    lines=Path(args.assignment).read_text().splitlines()
    assert "s SATISFIABLE" in lines
    assignment={int(x) for line in lines if line.startswith("v ") for x in line[2:].split() if int(x)>0}
    chosen=sorted(m for m,v in mvar.items() if v in assignment)
    covered={}
    requested = set(sorted(groups,key=lambda g:(len(groups[g]),g))[:args.cover])
    for g,available in sorted(groups.items()):
        matching=available.intersection(chosen)
        assert len(matching)<=1, ("multiple native carriers",g,matching)
        if g in requested: assert matching, ("uncovered requested native orbit",g)
        if matching: covered[g]=list(next(iter(matching)))
    assert len({h for h,q in chosen})==len(chosen)
    short=set(anchors)
    long=set()
    for h,q in chosen:
        for k,a in enumerate(geom[h]):
            (short if q>>k&1 else long).add(a)
    assert not short&long
    for (a,q),(b,r) in itertools.combinations(chosen,2):
        intersection=set(geom[a])&set(geom[b])
        assert len(intersection)<=1 and intersection<=short
    for a,b in itertools.combinations(sorted(short),2): assert not short.intersection(other_points(a,b))
    result={"sample":323,"condition":"D112=1637, proposed maximal pivot","pivot":args.pivot,
            "required_groups":sorted(requested),"native_groups_covered":len(covered),"distinct_hosts":len(chosen),
            "marked_shorts_including_anchors":sorted(roots[s] for s in short),
            "distinct_covered_ordinary_points":len(long),"chosen_by_group":covered,
            "cnf_sha256":sha(Path(args.cnf).read_bytes()),"mark_input_sha256":sha(Path(args.marks).read_bytes()),
            "statement":"Joint native assignment in the indicated partial catalogue and cap relaxation. Completing the remaining ambient hosts and verifying the registered model are additional requirements."}
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    p=argparse.ArgumentParser()
    for key in ["domain","signed","forced","marks","cnf"]: p.add_argument("--"+key,required=True)
    p.add_argument("--pivot",type=int,required=True)
    p.add_argument("--cover",type=int,choices=range(1,38),default=37)
    p.add_argument("--assignment")
    args=p.parse_args()
    if args.assignment: verify(args)
    else: encode(args)
