"""Exact parity-flow upper bound on every odd pole at a specified Q width."""
from collections import defaultdict
import json
from math import lcm, prod


Q = [(10,-2),(-3,11),(-10,18),(25,-17),(7,5),(4,8),(3,9),(0,12)]


def slots(C):
    # Rebuild physically occupied slots from translated bulk and complement,
    # independent of the formula used by the search.
    occupied = [{C+8*j-e[k] for j in range(100) for e in Q} for k in (0,1)]
    return [set(range(C+10))-side for side in occupied]


def sums(terms):
    choices = {0:0}
    for group in terms:
        nxt = {}
        for x,f in choices.items():
            for dx,df in group:
                n = x+dx
                nxt[n] = max(nxt.get(n,-1000), f+df)
        choices = nxt
    return choices


def zero_flow_max(edges, C):
    # At a fixed sum and |difference| there is a single unordered pair.
    # Two opposite arcs at that pair would already be a disjoint 2-cycle.
    W = lcm(*(abs(b-a) for a,b in edges))
    options = defaultdict(lambda: [(0,0)])
    for a,b in edges:
        options[abs(b-a)].append((W//(b-a), 1 if a%2==C%2 else -1))
    left, right = [], []
    for g in sorted(options.values(), key=len, reverse=True):
        side = left if prod(map(len,left)) <= prod(map(len,right)) else right
        side.append(g)
    x,y = sums(left),sums(right)
    return max(f + y[-k] for k,f in x.items() if -k in y)


def main():
    checked = []
    for C in range(25,43):
        os,ins = slots(C)
        P = {u for u in os|ins if u%2 == C%2}
        assert len(os&P)-len(ins&P) == 4
        assert len(os-P)-len(ins-P) == -3
        edges = defaultdict(list)
        for a in os:
            for b in ins:
                if (a+b)%2: edges[a+b].append((a,b))
        poles = {s:zero_flow_max(es,C) for s,es in sorted(edges.items())}
        assert all(v==0 for v in poles.values())
        checked.append({"C":C,"odd_poles":len(poles),"legal_odd_arcs":sum(map(len,edges.values())),
                        "maximum_by_pole":poles})
    data = {"method":"disjoint-halves exact weighted-sum dynamic programming",
            "widths":checked,"status":"all maximum local net flows equal zero"}
    print(json.dumps(data,sort_keys=True,separators=(",",":")))


if __name__ == "__main__":
    main()
