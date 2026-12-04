"""Shared incidence primitives, built by taking simplicial boundaries twice."""
from itertools import combinations
EDGES=list(combinations(range(4),2))
def boundary(vertices):
    return [(vertices[:i]+vertices[i+1:],(-1)**i) for i in range(len(vertices))]
FACES=[(s,[(EDGES.index(e),u) for e,u in boundary(f)]) for f,s in boundary(tuple(range(4)))]
def records(values):
    result=[]
    for boundary_sign,face in FACES:
        occ=[(e,abs(values[e]),s*(1 if values[e]>0 else -1)) for e,s in face if values[e]]
        groups={}
        for e,c,sign in occ:groups.setdefault(c,[]).append((e,sign))
        if len(occ)==1 or len(occ)==2 and len(groups)!=1:return
        target=max(groups,key=lambda c:len(groups[c])) if groups else None
        other=next((c for c in groups if c!=target),target)
        result.append((boundary_sign,occ,groups,other,target))
    return result
def physical_locks(locked,ordinary):
    # Compute connected components of the six-element "must be in the same cluster" relation.
    # This only tests implications; no edge contraction occurs in the original geometry.
    reach=[{i} for i in range(6)]
    for block in locked:
        joined=set.union(*(reach[k] for k in block))
        for k in joined:reach[k]=joined
    coincident={}
    for a,b,isbad in ordinary:
        pair=tuple(sorted((min(reach[a]),min(reach[b]))))
        if pair[0]==pair[1] and isbad:return False
        coincident.setdefault(pair,[]).append(isbad)
    return not any(len(v)>1 and any(v) for v in coincident.values())
def tot(group):
    return sum(x for _,x in group)
def normalized(vec):
    sign=next((1 if x>0 else -1 for x in vec if x),1)
    return tuple(sign*x for x in vec),sign
