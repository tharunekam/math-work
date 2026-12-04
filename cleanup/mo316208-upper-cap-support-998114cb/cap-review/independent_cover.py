"""Independent exact-cover replay, using disjoint halves to construct pole rows."""
from collections import Counter, defaultdict
from itertools import product
import json
from math import lcm, prod
from sys import argv

from check_flux import Q, slots


TILE = [(-4,6),(-2,10),(4,0),(7,9),(9,-1),(11,13),
        (12,8),(13,7),(14,-4),(16,4),(20,16)]
UP = (-192,-184,-190,-182)
DOWN = (-191,-183,-175)


def arc_sets(groups):
    for choice in product(*groups):
        yield sum(x for x,e in choice), tuple(e for x,e in choice if e is not None)


def pole_rows(arcs):
    ds = defaultdict(list)
    multiplier = lcm(*(abs(b-a) for a,b in arcs))
    for a,b in arcs:
        ds[abs(b-a)].append((multiplier//(b-a),(a,b)))
    left, right = [], []
    for es in sorted(ds.values(),key=lambda x:-len(x)):
        side = left if prod(map(len,left))<=prod(map(len,right)) else right
        side.append([(0,None),*es])
    right_by_sum = defaultdict(list)
    for value,row in arc_sets(right): right_by_sum[value].append(row)
    for value,row in arc_sets(left):
        for right_row in right_by_sum.get(-value,()):
            result = row+right_row
            if result: yield result


def contracted_bulk(C,os,ins):
    # Use the unreflected relative coordinates of the archived finite witness.
    g={8*j+a:8*j+b for j in range(-90,1) for a,b in Q}
    high=lambda v:("high",C-v)
    starts = [(high(C-x),C-x) for x in ins]+[(("start",2+i),x) for i,x in enumerate(UP)]
    ends = {C-x:high(C-x) for x in os}
    ends.update({x:("end",i+3) for i,x in enumerate(DOWN)})
    links={}
    visited=set()
    targets=set()
    for start,x in starts:
        while x not in ends:
            assert x in g and x not in visited
            visited.add(x)
            x=g[x]
        end=ends[x]
        assert end not in targets
        targets.add(end)
        if start!=end: links[start]=end
    assert targets==set(ends.values())
    return links


def compatible(graph):
    desired=(0,1,3,4,2,5)
    # Each directed forest has disjoint paths, so any already fixed
    # boundary-to-boundary connection and every finite cycle are permanent.
    seen=set()
    for v in list(graph):
        if v in seen: continue
        path=set()
        while v in graph and v not in seen:
            if v in path: return False
            path.add(v)
            v=graph[v]
        seen.update(path)
    for i,j in enumerate(desired):
        p=("start",i)
        while p in graph: p=graph[p]
        if p[0]=="end" and p[1]!=j: return False
    return True


def search_width(C):
    os,ins=slots(C)
    front=contracted_bulk(C,os,ins)
    gs=defaultdict(list)
    for a in os:
        for b in ins:
            if a!=b: gs[a+b].append((a,b))
    library=[(s,r) for s,es in sorted(gs.items()) for r in pole_rows(es)]
    counts=Counter()
    nodes=0
    translations=0
    for shift in range(C+10-20):
        if shift%2!=C%2: continue
        motif=[((a+shift if a>=0 else a),(b+shift if b>=0 else b)) for a,b in TILE]
        mo={a for a,b in motif if a>=0}
        mi={b for a,b in motif if b>=0}
        if not mo<=os or not mi<=ins:continue
        translations+=1
        motif_graph={
            (("high",a) if a>=0 else ("start",{2:0,4:1}[-a])):
            (("high",b) if b>=0 else ("end",{1:1,4:2}[-b])) for a,b in motif}
        assert set(front).isdisjoint(motif_graph)
        base=front|motif_graph
        for sink in sorted(os-mo):
            if sink%2!=C%2:continue
            graph=base|{("high",sink):("end",0)}
            if not compatible(graph):
                counts["fixed_incompatible"]+=1
                continue
            todo={(0,a) for a in os-mo-{sink}}|{(1,b) for b in ins-mi}
            constraints=[]
            links=[]
            incident=defaultdict(set)
            for s,r in library:
                need={(0,a) for a,b in r}|{(1,b) for a,b in r}
                if len(need)!=2*len(r) or not need<=todo:continue
                delta={("high",a):("high",b) for a,b in r}
                if not compatible(graph|delta):continue
                need.add((2,s))
                i=len(constraints)
                constraints.append(need)
                links.append(delta)
                for k in need: incident[k].add(i)
            # Primary columns are uncovered directed slots. A pole is a
            # secondary column: the chosen entire pole row occurs at most once.
            def visit(remaining,permitted,edges):
                nonlocal nodes
                nodes+=1
                if not remaining:return True
                choices=min((permitted & incident[k] for k in remaining),key=len)
                for i in sorted(choices):
                    following=edges|links[i]
                    if not compatible(following):continue
                    taken=constraints[i]
                    block=set().union(*(incident[k] for k in taken))
                    if visit(remaining-taken,permitted-block,following):return True
                return False
            if visit(todo,set(range(len(constraints))),graph):
                raise RuntimeError(f"unexcluded case C={C} s={shift} z={sink}")
            counts["exact_cover_impossible"]+=1
    return {"C":C,"translations":translations,"combinations":sum(counts.values()),
            "nonempty_neutral_pole_rows":len(library),"search_nodes":nodes,"outcomes":counts}


if __name__=="__main__":
    for C in range(int(argv[1]),int(argv[2])+1):
        print(json.dumps(search_width(C),sort_keys=True),flush=True)
