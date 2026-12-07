from itertools import combinations, permutations
from collections import Counter
from pathlib import Path
import json
H=list(range(5))
V=list(combinations(H,2))
E=[(i,j) for i,j in combinations(range(10),2) if not set(V[i]).intersection(V[j])]
assert len(E)==15
eids={x:i for i,x in enumerate(E)}
vmap={x:i for i,x in enumerate(V)}
perms=[]
for p in permutations(H):
    v=[vmap[tuple(sorted(p[x] for x in h))] for h in V]
    perms.append([eids[tuple(sorted((v[i],v[j])))] for i,j in E])
def key(I):
    return min(tuple(sorted(p[x] for x in I)) for p in perms)
def shape(I):
    G=[set() for i in V]
    for z in I:
        i,j=E[z];G[i].add(j);G[j].add(i)
    comps=[];todo=set(range(10))
    while todo:
        x=todo.pop();C={x};stack=[x]
        while stack:
            y=stack.pop()
            for z in G[y]&todo:todo.remove(z);C.add(z);stack.append(z)
        ds=[len(G[y]) for y in C]
        comps.append(("C" if min(ds)==2 else "P",len(C)))
    endpoints=[i for i,S in enumerate(G) if len(S)==1];contains=sum(len(S)==0 for S in G)
    if len(endpoints)==2:
        i,j=endpoints; common_medium=not(set(V[i])&set(V[j])) and j not in G[i]
    else:common_medium=False
    s=sorted(next(iter(set(H)-set(V[E[x][0]])-set(V[E[x][1]]))) for x in I)
    return sorted(comps), common_medium, tuple(sorted(Counter(s)[j] for j in H))
orbits={}
for I in combinations(range(15),9):
    count=Counter(x for t in I for x in E[t])
    if max(count.values())>2:continue
    A=key(I);orbits[A]=orbits.get(A,0)+1
data=[]
for I,k in sorted(orbits.items()):
    sh,shared,missing=shape(I)
    data.append(dict(orbit_size=k,indices=I,shape=sh,common_medium=shared,single_max_outside_light_counts=missing))
print("number",sum(orbits.values()),"orbits",len(orbits));print(Counter((tuple(tuple(x) for x in u['shape']),u['common_medium']) for u in data))
print(data)
Path("petersen-light-matchings.json").write_text(json.dumps(dict(maxima=H,vertices=V,edges=E,orbits=data))+"\n")
