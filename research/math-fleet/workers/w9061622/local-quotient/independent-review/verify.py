"""Independent enumeration of the six exterior vertices and one optional remainder."""
from itertools import combinations,product
from collections import Counter
import json

core=range(4)
fixed={(0,1),(2,3)}
for c in core:
    fixed.add((c,4+(c%2)))
    fixed.add((c,6+c))
pairs=list(combinations(range(4,10),2))

def graph(n,edges):
    a=[0]*n
    for x,y in edges:a[x] |= 1<<y;a[y] |= 1<<x
    return a

def count(a,x,y):return (a[x]&a[y]).bit_count()

def valid(a):
    if any(count(a,x,y)>1 for x,y in combinations(range(len(a)),2)):return False
    if [a[x].bit_count() for x in core] != [3]*4:return False
    for x in core:
        actual={y for y in range(len(a)) if y!=x and count(a,x,y)==0}
        if actual != {(x+1)%4,(x-1)%4}:return False
    return True

hist=Counter();models=[]
for m in range(1<<15):
    edges=fixed|{edge for j,edge in enumerate(pairs) if m>>j&1}
    a=graph(10,edges)
    if not all(count(a,x,w)==1 for x in core for w in range(4,10)):continue
    hist['unique_boundary_codegrees']+=1
    if not valid(a):continue
    hist['valid_order10']+=1
    rows=[(a[w]>>4)&63 for w in range(4,10)]
    options=[]
    for r in range(64):
        b=graph(11,edges|{(i+4,10) for i in range(6) if r>>i&1})
        if valid(b):options.append((r,b))
    hist['valid_order11']+=len(options)
    for (r,b),(s,_) in product(options,repeat=2):
        for extra in [False,True]:
            f=edges|{(i+4,10) for i in range(6) if r>>i&1}|{(i+4,11) for i in range(6) if s>>i&1}
            if extra:f.add((10,11))
            hist['attempted_order12']+=1
            assert not valid(graph(12,f))
    models.append({'boundary':rows,'order10_degrees':[r.bit_count() for r in a], 'order11':[(r,[x.bit_count() for x in b]) for r,b in options]})
print(json.dumps({'boundary_assignments_checked':1<<15,'counts':hist,'models':models},indent=2))
