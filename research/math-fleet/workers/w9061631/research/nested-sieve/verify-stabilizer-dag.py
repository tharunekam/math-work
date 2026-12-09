"""Exhaust the graph of finite divisor-residue sets for six unit groups."""
from collections import deque
from functools import lru_cache
from math import gcd
import json

def certify(modulus):
    units = [i for i in range(modulus) if gcd(i,modulus)==1]
    ids = {u:i for i,u in enumerate(units)}
    full = (1 << len(units)) - 1
    perms = [[ids[u*v % modulus] for v in units] for u in units]
    @lru_cache(maxsize=None)
    def translate(g,mask):
        answer = 0
        b = mask
        while b:
            j = b & -b
            answer |= 1 << perms[g][j.bit_length()-1]
            b ^= j
        return answer
    start = 1 << ids[1]
    queue = deque([start])
    states = {start}
    outgoing = {}
    stabilizers = {}
    while queue:
        s = queue.popleft()
        targets = []
        keep = 0
        for g in range(len(units)):
            t = s | translate(g,s)
            if s==t:
                keep |= 1 << g
                continue
            targets.append((g,t))
            if t not in states:
                queue.append(t)
                states.add(t)
        outgoing[s] = targets
        stabilizers[s] = keep
    ordered = sorted(states,key=int.bit_count)
    # A stable predecessor factor also stabilizes the final set. This
    # accounts for arbitrary repetitions that do not enlarge the set.
    for s,edges in outgoing.items():
        for g,t in edges:
            assert stabilizers[s] & ~stabilizers[t] == 0
    indices = {}
    for H in sorted({stabilizers[s] for s in ordered if s != full}):
        max_outside = {start:0}
        for s in ordered:
            if s not in max_outside:
                continue
            for g,t in outgoing[s]:
                n = max_outside[s] + (not (H >> g & 1))
                max_outside[t] = max(max_outside.get(t,0),n)
        ix = len(units)//H.bit_count()
        maximum = max(max_outside[s] for s in ordered if s!=full and stabilizers[s]==H)
        assert maximum <= ix-2
        if ix==2:
            assert maximum==0
        indices[ix] = max(maximum,indices.get(ix,0))
    return {"modulus":modulus,"order":len(units),"attainable_sets":len(states),
            "proper_sets":len(states)-1, "strict_edges":sum(map(len,outgoing.values())),
            "max_outside_by_stabilizer_index":dict(sorted(indices.items()))}

totals = [certify(d) for d in (4,9,14,19,24,34)]
print(json.dumps({"groups":totals,"states":sum(r["attainable_sets"] for r in totals),
                  "strict_edges":sum(r["strict_edges"] for r in totals)},indent=2))
