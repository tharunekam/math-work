"""Constructive probe for four marks on newly admitted primitive shapes."""
import json,sys,time
from pathlib import Path
from math import isqrt,prod
from collections import Counter
from orbit_pilot import solve as orbit_sieve,older
from shape_pell import configurations,options,solve_norm
H=int(sys.argv[1]); bound=int(sys.argv[2]); reduced_cap=int(sys.argv[3]); stream_cap=int(sys.argv[4]);counts=Counter();hits=[];open_shapes=[]
for row in configurations(H):
    if max(map(abs,row['k']))<=28:continue
    counts['newShapes']+=1
    if row['obstruction']:
        counts['localObstruction']+=1;continue
    proofs=orbit_sieve(row,reduced_cap)
    if any(p['done'] for p in proofs):
        counts['orbitObstruction']+=1;continue
    A,B=row['slopes'],row['offset']
    plans=options(A,B)
    if not plans or plans[0][0]>stream_cap:
        counts['streamBudgetSkip']+=1;open_shapes.append(dict(**row,status='streamBudgetSkip'));continue
    score,i,j,D,N,u,v,fs=plans[0]
    nmax=(10**bound-row['D0'])//row['L']
    Umax=u*isqrt(A[i]*nmax+B[i])
    count=0;usable=0
    for U,V in solve_norm(D,N,Umax,fs):
        count+=1
        if U%u or V%v:continue
        n,r=divmod((U//u)**2-B[i],A[i])
        if r or not 0<=n<=nmax:continue
        assert (V//v)**2==A[j]*n+B[j]
        usable+=1
        if not all(isqrt(a*n+b)**2==a*n+b for a,b in zip(A,B)):continue
        d=row['D0']+row['L']*n; M=row['M']; K=row['k']
        abc=[(d-M*k)//(k*k) for k in K]
        xs=sorted(set(row['x']+[4*d//(M*M)]))
        if len(set(abc))<3 or len(xs)!=4:continue
        ys=[isqrt(prod(1+a*x for a in abc)) for x in xs]
        assert all(y*y==prod(1+a*x for a in abc) for x,y in zip(xs,ys))
        hits.append(dict(abc=abc,x=xs,y=ys,M=M,K=K,d=d))
    counts['finiteSearches']+=1;counts['finiteNormRecords']+=count;counts['usablePairHits']+=usable
    open_shapes.append(dict(**row,D=D,N=N,pair=[i,j],streams=score,normRecords=count,usable=usable,status='finite'))
print(json.dumps(dict(maxAbsLabel=H,excludingThrough=28,anchorBoundPower10=bound,
 maxReducedY=reduced_cap,maxNormStreams=stream_cap,counts=counts,hits=hits,
 remaining=open_shapes),indent=2))
