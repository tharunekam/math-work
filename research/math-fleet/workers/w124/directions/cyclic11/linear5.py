"""Full C11 lifting with the five transversal rows t*a_i, t in T."""
from collections import Counter
from itertools import combinations,permutations,product
from functools import lru_cache
from pathlib import Path
import json
from quotient5 import get

F=set(range(11))
distances=set(range(1,6))
def d(x,y):return min((x-y)%11,(y-x)%11)
def sub(X,Y):return frozenset((x-y)%11 for x in X for y in Y)
def shift(X,t):return tuple((x+t)%11 for x in X)
def scale(X,t):return tuple(sorted((x*t)%11 for x in X))
@lru_cache(None)
def anchors(x,y,target):
    return tuple((a,b) for a in range(11) for b in range(11)
                 if sub((a,),x)|sub(y,(b,))==target)
@lru_cache(None)
def lastshift(dx,dy,target):
    return tuple(t for t in range(11) if sub(shift((0,dy),t),(0,dx))==target)

def bits(n):return 1<<n
def lift(T):
    (triangles,edges),=get()
    atoms=[(x,(0,y)) for x in combinations(range(11),3) for y in range(1,6)
            if sub((0,y),x)==F-set(T)]
    possible={v:[(scale(x,v),scale(y,v)) for x,y in atoms] for v in range(1,11)}
    target={v:frozenset(F-set(scale(T,v))) for v in range(1,11)}
    predecessor=[edges.index(i) for i in range(6)]
    counts=Counter()
    for tail in permutations(range(2,11),4):
        slopes=(0,1)+tail;counts['slopes']+=1
        def delta(i,j):return (slopes[j]-slopes[i])%11
        choices=[possible[delta(i,edges[i])] for i in range(6)]
        for six in product(*choices):
            counts['atom_assignments']+=1
            final=[]
            for i in range(6):
                x=six[i][0];y=six[predecessor[i]][1]
                covered={d(a,b) for a,b in combinations(x,2)}|{d(*y)}
                if len(covered)!=4:break
                final.append(next(iter(distances-covered)))
            if len(final)!=6:continue
            counts['within_compatible']+=1
            # z[i] is the coordinate of the single point of fibre i^1 in
            # sparse row i. For each partner pair the two 3-point differences
            # together must exactly cover the unused six differences.
            pairs=[anchors(six[i][0],six[i+1][0],target[delta(i,i+1)]) for i in [0,2,4]]
            for assignment in product(*pairs):
                z=sum(assignment,())
                counts['matched_singles']+=1
                restrictions={}
                for i in range(6):
                    first=i^1;second=edges[i]
                    partial=sub(six[i][1],(z[i],))
                    goal=target[delta(first,second)]
                    if not partial<=goal:break
                    restrictions[first,second]=lastshift(final[first],final[second],goal-partial)
                    restrictions[second,first]=tuple(-x%11 for x in restrictions[first,second])
                if len(restrictions)!=12:continue
                def endings(triple):
                    p,q,r=triple
                    return [(0,v,w) for v in restrictions[p,q] for w in restrictions[p,r]
                            if (w-v)%11 in restrictions[q,r]]
                for completion in product(*(endings(t) for t in triangles)):
                    bases=[]
                    for t in T:bases.append(tuple(11*i+(t*slopes[i])%11 for i in range(6)))
                    for i,(x,y) in enumerate(six):
                        bases.append(tuple([11*i+a for a in x]+[11*edges[i]+a for a in y]+[11*(i^1)+z[i]]))
                    for triple,align in zip(triangles,completion):
                        bases.append(tuple(11*i+x for i,o in zip(triple,align) for x in shift((0,final[i]),o)))
                    design=sorted({tuple(sorted(11*(x//11)+(x+t)%11 for x in row)) for t in range(11) for row in bases})
                    assert len(design)==143
                    assert Counter(p for row in design for p in combinations(row,2))==Counter(combinations(range(66),2))
                    counts['verified_designs']+=1
                    name='candidate-'+''.join(map(str,T))+'-'+str(counts['verified_designs'])+'.txt'
                    if counts['verified_designs']<=30:
                        Path(name).write_text(''.join(' '.join(str(x+1) for x in row)+'\n' for row in design))
    return dict(T=T,atom_shapes=len(atoms),**counts)
if __name__=='__main__':
    families=sorted({min(tuple(sorted((a*t+b)%11 for t in T)) for a in range(1,11) for b in range(11))
                     for T in combinations(range(11),5)})
    for T in families:print(json.dumps(lift(T)),flush=True)
