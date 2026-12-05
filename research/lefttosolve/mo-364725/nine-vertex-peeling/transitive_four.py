"""Complete transitive nine-point four-dimensional cases in the sparse/dense gap."""
from collections import Counter
from itertools import combinations
import json

vertices=range(9)
tops=tuple(sum(1<<v for v in t) for t in combinations(vertices,5))
ridges=tuple(sum(1<<v for v in t) for t in combinations(vertices,4))
triangles=tuple(sum(1<<v for v in t) for t in combinations(vertices,3))
def boundary(faces, lower):
    idx={r:i for i,r in enumerate(lower)}
    return {f:sum(1<<idx[f^(1<<v)] for v in vertices if f>>v&1) for f in faces}
top2=boundary(tops,ridges)
ridge2=boundary(ridges,triangles)

def rank2(cols):
    p={}
    for x in cols:
        while x:
            j=x.bit_length()-1
            if j not in p:p[j]=x;break
            x^=p[j]
    return len(p)

def translate(v,g,group):
    if group=="cyclic":return (v+g)%9
    return 3*((v//3+g//3)%3)+(v%3+g%3)%3

def orbit_list(group):
    orbits={}
    for t in tops:
        orbit=tuple(sorted({sum(1<<translate(v,g,group) for v in vertices if t>>v&1)
                            for g in vertices}))
        orbits[min(orbit)]=orbit
    assert len(orbits)==14 and all(len(o)==9 for o in orbits.values())
    return list(orbits.values())

def classify(F):
    if rank2(top2[t] for t in F)!=len(F):return "binary_top_dependency"
    occupied={t^(1<<v) for t in F for v in vertices if t>>v&1}
    if rank2(ridge2[r] for r in occupied)!=len(occupied)-len(F):return "binary_closure_H3"
    return "unresolved"

if __name__=="__main__":
    for group in ("cyclic","elementary"):
        orbits=orbit_list(group)
        for count in (4,5):
            results=Counter()
            for slots in combinations(orbits,count):
                F=sorted(t for orbit in slots for t in orbit)
                label=classify(F);results[label]+=1
                if label=="unresolved":print("unresolved",group,F,flush=True)
            print(json.dumps({"action":group,"f":9*count,"counts":results}),flush=True)
