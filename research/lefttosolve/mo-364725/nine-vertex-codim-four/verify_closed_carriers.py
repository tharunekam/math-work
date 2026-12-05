"""Check the two nine-vertex codimension-four gaps by exact missing-triangle search."""
from itertools import combinations
from collections import Counter
import argparse
import json

POINTS = tuple(range(8))
EDGES = tuple(combinations(POINTS, 2))
TRIPLES = tuple(combinations(POINTS, 3))
FOURS = tuple(combinations(POINTS, 4))
EDGE_ID = {e:i for i,e in enumerate(EDGES)}
TRIPLE_ID = {t:i for i,t in enumerate(TRIPLES)}
FULL = (1 << len(TRIPLES)) - 1
AT_VERTEX = tuple(sum(1 << i for i,t in enumerate(TRIPLES) if v in t) for v in POINTS)
IN_FOUR = tuple(sum(1 << TRIPLE_ID[t] for t in combinations(q,3)) for q in FOURS)
TRI_EDGES = tuple(sum(1 << EDGE_ID[e] for e in combinations(t,2)) for t in TRIPLES)
ALL_FOURS = tuple(combinations(range(9),4))
ALL_COLUMNS = {t:sum(1<<i for i,q in enumerate(ALL_FOURS) if set(t)<=set(q))
               for t in combinations(range(9),3)}


def survives_binary(graph, chosen):
    columns = [ALL_COLUMNS[e+(8,)] for j,e in enumerate(EDGES) if graph>>j & 1]
    columns += [ALL_COLUMNS[t] for j,t in enumerate(TRIPLES) if chosen>>j & 1]
    pivots = {}
    for column in columns:
        while column:
            r = column.bit_length()-1
            if r not in pivots:
                pivots[r] = column
                break
            column ^= pivots[r]
        if not column:
            return False
    return True


def carriers(graph, total, stats, output):
    degree = [sum(1 for j,e in enumerate(EDGES) if graph>>j & 1 and v in e) for v in POINTS]
    if max(degree)==7:
        return
    shell = [(graph & e).bit_count() for e in TRI_EDGES]
    forced = sum(1<<i for i, hits in enumerate(shell) if hits==1)
    absent = sum(1<<i for i, hits in enumerate(shell) if hits==0)
    quota = total-10
    if forced.bit_count()>quota or not survives_binary(graph,forced):
        return
    stats["eligible_links"] += 1
    for exception in ([-1] if total==30 else range(-1,len(TRIPLES))):
        special = 0 if exception<0 else 1<<exception
        selected = forced | special
        excluded = absent & ~special
        if selected & excluded:
            continue
        if exception < 0:
            lower = [10-d for d in degree]
            upper = [10+(total-30)*3-d for d in degree]
        else:
            lower = [10+int(v in TRIPLES[exception])-degree[v] for v in POINTS]
            upper = lower[:]
        # Restricted terminal degree sum yields precisely the three excess incidences for f=31.
        def search(selected, excluded):
            stats["visits"] += 1
            while True:
                if selected & excluded:
                    return
                open_choices = FULL ^ (selected | excluded)
                add=0
                remove=0
                constraints = [(FULL,quota,quota)]
                constraints += list(zip(AT_VERTEX,lower,upper))
                for mask,lo,hi in constraints:
                    count = (selected & mask).bit_count()
                    left = open_choices & mask
                    if count>hi or count+left.bit_count()<lo:
                        return
                    if count==hi:
                        remove |= left
                    if count+left.bit_count()==lo:
                        add |= left
                for mask in IN_FOUR:
                    leftover = open_choices & mask
                    one = selected & mask
                    if one.bit_count()==1 and one != special:
                        if not leftover:
                            return
                        if leftover.bit_count()==1:
                            add |= leftover
                    elif not one and leftover.bit_count()==1 and leftover != special:
                        remove |= leftover
                if add & remove:
                    return
                if not (add | remove):
                    break
                selected |= add
                excluded |= remove
            if not open_choices:
                if special:
                    has_exception = shell[exception]==0 or any(
                        (mask & selected)==special for mask in IN_FOUR if mask & special)
                    if not has_exception:
                        return
                stats["degree_and_closure_terminals"] += 1
                if survives_binary(graph,selected):
                    stats["binary_independent_terminals"] += 1
                    print(json.dumps({"total":total,"graph":graph,"outside":selected,
                                      "exception":exception}),file=output,flush=True)
                return
            # Prefer a tight positive clause, then a degree constraint with few choices.
            best = open_choices
            for mask in IN_FOUR:
                chosen = mask & selected
                if chosen.bit_count()==1 and chosen != special:
                    candidates=mask & open_choices
                    if candidates.bit_count()<best.bit_count():
                        best=candidates
            for mask in AT_VERTEX:
                candidates=mask & open_choices
                if 0<candidates.bit_count()<best.bit_count():
                    best=candidates
            choice=best & -best
            search(selected | choice,excluded)
            search(selected,excluded | choice)
        search(selected,excluded)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("graphs")
    parser.add_argument("output")
    parser.add_argument("--total",type=int,choices=(30,31),required=True)
    parser.add_argument("--start",type=int,default=0)
    parser.add_argument("--stop",type=int)
    args=parser.parse_args()
    with open(args.graphs) as inp:
        graphs=list(map(int,inp))[args.start:args.stop]
    stats=Counter()
    with open(args.output,"w") as output:
        for graph in graphs:
            carriers(graph,args.total,stats,output)
    print(json.dumps({"total":args.total,"links":len(graphs),"stats":dict(stats)}))
