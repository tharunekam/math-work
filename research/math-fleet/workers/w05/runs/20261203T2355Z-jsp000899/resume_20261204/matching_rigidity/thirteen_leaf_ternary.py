"""Rank filtering for three subangles in thirteen-endpoint leaf cycles."""
from collections import Counter
from itertools import product
from math import gcd
from thirteen_leaf_binary import shapes

E=((1,0,0),(0,1,0),(0,0,1))
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def minus(x,y):return tuple(a-b for a,b in zip(x,y))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def cross(x,y):return (x[1]*y[2]-x[2]*y[1], x[2]*y[0]-x[0]*y[2], x[0]*y[1]-x[1]*y[0])

def classes(w,core,short):
    H={(i+6)%13 for i in short}
    covered={(i+j)%13 for i in H for j in range(6)}
    centers={(i+j)%13 for i in H for j in range(1,6)}
    high2={i for i in range(13) if sum((i-j)%13 in short for j in range(4))==4}
    r=len(w);h=r//2
    source={core[i]:[(core[(i+h)%r]+j)%13 for j in range(w[i]+1)] for i in range(r)}
    for b in product(*(range(2 if i in covered else 3) for i in range(13))):
        if len(set(b))!=3:continue
        # All H chords yield the same G value, so pair types are incomparable.
        pairs={tuple(sorted((b[(i-1)%13],b[(i+5)%13]))) for i in short}
        if any(x!=y and all(a<=d for a,d in zip(x,y)) for x in pairs for y in pairs):continue
        counts=tuple(b.count(i) for i in range(3))
        # The central angle at a leaf is zero; at a parent it is its gap sum.
        # F increases in its two outer arguments and decreases in the middle one.
        two=[]
        for i in range(13):
            left=b[(i-1)%13];right=b[i]
            middle=tuple(sum(b[j]==k for j in source.get(i,())) for k in range(3))
            # Cumulative counts encode sum ordering for all increasing angles.
            key=(min(left,right),max(left,right),-sum(middle),-sum(middle[1:]),-middle[2])
            lo=2+max(left,right)
            hi=3 if i in centers else (5 if (i-1)%13 in high2 else 4)
            two.append((key,lo,hi,i))
        fixed={}
        for key,lo,hi,i in sorted(two,key=lambda item:sum(item[0])):
            if key not in fixed:fixed[key]=lo
            fixed[key]=max([lo]+[v+1 for k,v in fixed.items() if k!=key and all(j<=l for j,l in zip(k,key))])
        if any(fixed[key]>hi for key,lo,hi,i in two):continue
        leaf_types={tuple(sorted((b[(i-1)%13],b[i]))) for i in centers if i not in source}
        relations=[]
        for u,v in sorted(leaf_types):
            rel=[]
            for val in range(max(u,v)+1,3):
                rel.append(minus(add(E[u],E[v]),E[val]))
            relations.append(rel)
        for rels in product(*relations):
            if not rels:
                yield b,counts,() 
                continue
            # Check if imposed angular equalities are compatible.
            nonprop=next((r for r in rels if cross(rels[0],r)!=(0,0,0)),None)
            if nonprop is None:
                yield b,counts,(rels[0],)
            else:
                v=cross(rels[0],nonprop)
                if v[0]<0:v=tuple(-c for c in v)
                if not 0<v[0]<v[1]<v[2] or any(dot(v,k) for k in rels):continue
                yield b,counts,(rels[0],nonprop)

def run():
 for w,core,short,cov in shapes():
    if len(w)!=7 or cov==13:continue
    nums=Counter()
    for b,counts,rels in classes(w,core,short):
        nums[len(rels)]+=1
    print(w,dict(nums),flush=True)
if __name__=='__main__':run()
