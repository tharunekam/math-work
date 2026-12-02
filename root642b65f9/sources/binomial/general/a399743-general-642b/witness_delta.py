"""Enumerate small conformal subrelations in the difference from the period-five row."""
import json
from collections import defaultdict
from itertools import combinations
from math import comb
from pathlib import Path

HERE = Path(__file__).parent
x = json.loads((HERE / 'row147-witness51.json').read_text())['folded_vector']
n = 147
m = n // 2

def s(k):
    return int(k % 5 == m % 5) - int(k % 5 == (m + 2) % 5)

w = [comb(n, k) for k in range(m + 1)]
r = [s(k) + s(n-k) for k in range(m + 1)]
d = [a-b for a,b in zip(x,r)]
assert not sum(a*b for a,b in zip(d,w))
active = [k for k,v in enumerate(d) if v]
items = [(k,(1 if d[k]>0 else -1)*a) for k in active for a in range(1,abs(d[k])+1)]
def total(group):
    return sum(w[k]*a for k,a in group)
def allowed(group):
    return len({k for k,a in group}) == len(group)
def table(size):
    t = defaultdict(list)
    for g in combinations(items,size):
        if allowed(g):
            t[total(g)].append(g)
    return t
tables = {s:table(s) for s in range(1,4)}
moves={}
for size in range(2,7):
    a=size//2
    b=size-a
    found=set()
    for u,groups in tables[a].items():
        opp=tables[b].get(-u,())
        for g in groups:
            for h in opp:
                if allowed(g+h):
                    found.add(tuple(sorted(g+h)))
    moves[size]=[{'change':g,'saving':sum(abs(r[k])-abs(r[k]+a) for k,a in g)} for g in sorted(found)]
partial=[0]
for k in active:
    partial.append(partial[-1]+w[k]*d[k])
intervals=[(active[a],active[b-1]) for a,b in combinations(range(len(partial)),2) if partial[a]==partial[b]]
result={'baseline_l1':sum(map(abs,r)), 'new_l1':sum(map(abs,x)), 'changed_coordinates':len(active),'changed_l1':sum(map(abs,d)), 'active_from_to':[active[0],active[-1]],'contiguous_subrelations':intervals,'conformal_moves_through_support_6':moves}
print(json.dumps(result,indent=2))
