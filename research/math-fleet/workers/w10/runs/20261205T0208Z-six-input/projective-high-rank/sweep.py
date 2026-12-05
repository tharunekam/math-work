"""All-common-translation six-subset test with a certified archimedean bound."""
from fractions import Fraction as Q
from itertools import combinations
from math import ceil,gcd,isqrt,lcm,prod
from pathlib import Path
import json,sys
from sympy import divisors
DIR=Path(__file__).resolve().parent
sys.path.insert(0,str(DIR.parent/'projective'))
from pair_bound import add,bound
from transport import source_options

def six_clique(edges):
    def find(candidates,need):
        if need==0:return []
        while candidates.bit_count()>=need:
            bit=candidates&-candidates;i=bit.bit_length()-1;candidates^=bit
            rest=find(edges[i]&candidates,need-1)
            if rest is not None:return [i]+rest
        return None
    return find((1<<len(edges))-1,6)

def choose_H(A,B,points):
    pair={}
    for i,j in combinations(range(len(points)),2):
        row=bound(A,B,[points[i],points[j]])
        if row is not None:pair[i,j]=row[0]
    vals=sorted(set(pair.values()))
    def failed(h):
        e=[0]*len(points)
        for i,j in combinations(range(len(points)),2):
            if (i,j) not in pair or pair[i,j]>h:e[i]|=1<<j;e[j]|=1<<i
        return six_clique(e)
    if not vals or failed(vals[-1]) is not None:return None
    lo=-1;hi=len(vals)-1
    while hi-lo>1:
        m=(hi+lo)//2
        if failed(vals[m]) is None:hi=m
        else:lo=m
    return dict(H=vals[hi],pairs=len(pair),above=sum(v>vals[hi] for v in pair.values()),lo=vals[lo] if lo>=0 else None,loSix=failed(vals[lo]) if lo>=0 else None)

def tiny(A,B,H):
    limit=Q(A*(H-B),B*(A+B))
    maxk=ceil((H-B)/(A+B))-1
    sol=[]; counts=dict(dMax=isqrt(max(0,ceil(limit)-1)),kMax=maxk,originCandidates=0,squareOrigins=0,boundedMarks=0)
    gd=list(map(int,divisors(A)))
    for d in range(1,counts['dMax']+1):
        v=d*d
        for g in gd:
            # m >= (u+Av)u/g. With u=gk, u+m<=Hv bounds k quadratically.
            J=A*v+g; K=(isqrt(J*J+4*g*int(H*v))-J)//(2*g)
            for k in range((B*v)//g+1,min(maxk,K)+1):
                u=int(g)*k
                if not B*v<u<H*v or gcd(u,d)!=1 or gcd(u,A)!=g:continue
                ds=(u+A*v,u,u-B*v);m=lcm(*ds)
                if u+m>H*v:continue
                counts['originCandidates']+=1
                w=prod(ds);y=isqrt(w)
                if y*y!=w:continue
                O=Q(u,v);h=Q(m,v);sc=tuple(m//z for z in ds);small=[]
                counts['squareOrigins']+=1
                for t in range(1,int((H-O)/h)+1):
                    z=prod(1+a*t for a in sc);s=isqrt(z)
                    if s*s==z:
                        X=O+h*t;Y=Q(s*y,d**3)
                        assert Y*Y==(X+A)*X*(X-B)
                        small.append((t,(X,Y)));counts['boundedMarks']+=1
                if small:sol.append((O,h,sc,small))
    return sol,counts

def match(rows):
    owner={}
    def augment(i,seen):
        for t in rows[i]:
            if t in seen:continue
            seen.add(t)
            if t not in owner or augment(owner[t],seen):
                owner[t]=i;return True
        return False
    for i in range(len(rows)):augment(i,set())
    return {i:t for t,i in owner.items()}

def sweep(A,B,points):
    graph=choose_H(A,B,points)
    if graph is None:return dict(status='no_uniform_bound')
    models,counts=tiny(A,B,graph['H']);choices=source_options(A,B,points);recs=[]
    for O,h,abc,small in models:
        shifts=set()
        for t,Z in small:
            for ch in choices:
                for U,V in ch:shifts.add(add(A,B,Z,(U,-V)))
        best={};bestT=None
        for T in shifts:
            rows=[]
            for ch in choices:
                labels=set()
                for P in ch:
                    C=add(A,B,T,P)
                    if C is None:continue
                    mark=(C[0]-O)/h
                    if mark.denominator==1 and mark>0:labels.add(int(mark))
                rows.append(sorted(labels))
            got=match(rows)
            if len(got)>len(best):best,bestT=got,T
        wit=[(i,t,isqrt(prod(1+a*t for a in abc))) for i,t in sorted(best.items())]
        assert all(y*y==prod(1+a*t for a in abc) for i,t,y in wit)
        recs.append(dict(O=O,h=h,abc=abc,small=[z[0] for z in small],shifts=len(shifts),bestWitness=wit,at=bestT))
    return dict(status='complete',graph=graph,stats=counts,models=recs)
