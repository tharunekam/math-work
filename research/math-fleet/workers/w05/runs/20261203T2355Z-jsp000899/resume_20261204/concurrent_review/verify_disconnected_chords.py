"""Check all local inequalities' cosine formulas through unique paths in the tree."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[1] / "matching_rigidity"))
from thirteen_forest_shapes import forest_shapes
from thirteen_multi_geometry import graph,angular_coordinates


def clean(poly):
    return {k:v for k,v in poly.items() if v}


def cosine_index(terms):
    k=tuple(terms)
    first=next((v for v in k if v),0)
    return tuple(-v for v in k) if first<0 else k


def check(J,K):
    edges,_,_,As,Fs,Gs,_=graph(J,K)
    # Rotating the near-opposite mask 6 steps gives the surviving long edges.
    adj=[[] for i in range(13)]
    for i in range(13):
        for length,selected in ((6,(i+7)%13 not in J),(5,i in J and i not in K)):
            if selected:
                j=(i+length)%13
                adj[i].append(j);adj[j].append(i)
    for i,ns in enumerate(adj):
        ns.sort(key=lambda j:(j-i)%13)
    sides=sorted({a for ns in adj for a in ns[:-1]})
    assert len(sides)==13-2*len(K)
    label={a:j for j,a in enumerate(sides)}
    zero=(0,)*len(sides)
    def vector(indices):
        counts=Counter(indices)
        return tuple(counts[s] for s in sides)
    def direct(start,end):
        parent={start:None};todo=[start]
        for u in todo:
            for v in adj[u]:
                if v not in parent:
                    todo.append(v);parent[v]=u
        if end not in parent:return None
        path=[end]
        while path[-1]!=start:
            path.append(parent[path[-1]])
        path.reverse()
        # Displacement along the first unit edge sets the coordinate phase.
        powers=[zero]
        for a,c,b in zip(path,path[1:],path[2:]):
            ai,bi=adj[c].index(a),adj[c].index(b)
            delta=vector(adj[c][min(ai,bi):max(ai,bi)])
            sign=1 if ai<bi else -1
            powers.append(tuple(x+sign*y for x,y in zip(powers[-1],delta)))
        squared=Counter({zero:len(powers)})
        for i,j in combinations(range(len(powers)),2):
            exponent=cosine_index(a-b for a,b in zip(powers[i],powers[j]))
            squared[exponent]+=2*(-1)**(j-i)
        return clean(squared)
    values={(i,d):direct(i,(i+d)%13) for i in range(13) for d in range(1,7)}
    values={node:expression for node,expression in values.items() if expression is not None}
    independent_ranks=tuple(label[s]+1 if s in label else 0 for s in range(13))
    assert values==angular_coordinates(J,K,independent_ranks)
    def expansion(const,pairs):
        p=Counter({zero:const})
        for coefficient,indices in pairs:
            p[vector(indices)]+=coefficient
        return clean(p)
    for node,m in As:
        assert values[node]==expansion(2,[(-2,m)])
    for node,a,b,m in Fs:
        a,b=(a,),(b,)
        assert values[node]==expansion(4,[(-2,a),(-2,b),(-2,m),(2,a+m),(2,m+b),(-2,a+m+b)])
    for node,m,n in Gs:
        assert values[node]==expansion(3,[(-2,m),(-2,n),(2,m+n)])
    return len(values), len(As),len(Fs),len(Gs)


if __name__=='__main__':
    counts=[check(J,K) for J,K in forest_shapes() if len(K)>1]
    assert len(counts)==251
    print("Disconnected forest shapes:",len(counts))
    print("All chord expressions and exact local A, F, G identities:",*map(sum,zip(*counts)))
