"""Exact rational replay of the detour example for projected stress pruning."""
from fractions import Fraction as F
from itertools import combinations
import json, sys

corners=[(0,0),(10,0),(10,3),(30,3),(30,0),(40,0)]
pts=[corners[0]]
for (x,y),(u,v) in zip(corners,corners[1:]):
    m=abs(u-x)+abs(v-y)
    for j in range(1,m+1):
        pts.append((x+j*(u-x)//m,y+j*(v-y)//m))

def sq(p,q): return sum((a-b)**2 for a,b in zip(p,q))
pairs=list(combinations(range(len(pts)),2))
d={e:sq(pts[e[0]],pts[e[1]]) for e in pairs}
E=[e for e in pairs if d[e]==1]
J=[e for e in pairs if d[e]==max(d.values())]
assert len(pts)==47 and len(set(pts))==47 and min(d.values())==1
assert E==[(i,i+1) for i in range(46)]
assert J==[(0,46)] and d[J[0]]==1600
# Directed arcs with horizontal projection, unit up and diameter down.
arcs=[]
for family,reverse in [(E,False),(J,True)]:
    for i,j in family:
        if pts[i][0]==pts[j][0]: continue
        if pts[i][0]>pts[j][0]: i,j=j,i
        arcs.append((j,i) if reverse else (i,j))
adj=[[] for _ in pts]
for i,j in arcs: adj[i].append(j)
def reach(i):
    seen={i}; todo=[i]
    while todo:
        for j in adj[todo.pop()]:
            if j not in seen: seen.add(j);todo.append(j)
    return seen
assert 46 not in reach(0)
inter=[(i,j) for i,j in arcs if i not in reach(j)]
assert (46,0) in inter
# Move left bottom block right by 1/10.  Exact squared distances.
new=[(F(x)+F(1,10) if y==0 and x<=10 else F(x), F(y)) for x,y in pts]
nd={e:sq(new[e[0]],new[e[1]]) for e in pairs}
assert len(set(new))==47 and min(nd.values())==1
assert max(nd.values())==F(399,10)**2
assert [e for e in pairs if nd[e]==max(nd.values())]==J
assert all(nd[e]>=1 for e in E)
assert all(nd[e]>1 for e in pairs if e not in E)
print(json.dumps(dict(python=sys.version,vertices=len(pts),unit_edges=len(E),diameter_pairs=len(J),matching=len(pts)//2,old_diameter_squared=str(max(d.values())),projected_arcs=len(arcs),inter_SCC_arcs=len(inter),new_min_squared=str(min(nd.values())),new_diameter_squared=str(max(nd.values())),new_diameter='399/10',pairs_checked=len(pairs),status='PASS'),indent=2))
