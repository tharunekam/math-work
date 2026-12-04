"""Exhaust common directions on the pair-field quartic using elliptic logarithms."""
import ast
import itertools
import json
import math
import sys
from collections import Counter,defaultdict
from pathlib import Path

def basis_add(basis,row,rank,p):
    v=list(row)
    for j in sorted(basis):
        if v[j]:
            u=v[j]
            v=[(x-u*y)%p for x,y in zip(v,basis[j])]
    j=next((k for k in range(rank) if v[k]),None)
    if j is None:return None if v[-1] else basis
    inv=pow(v[j],-1,p)
    return {**basis,j:[x*inv%p for x in v]}

def solutions(basis,rank,p):
    free=[j for j in range(rank) if j not in basis]
    for t in itertools.product(range(p),repeat=len(free)):
        x=[0]*rank
        for j,y in zip(free,t):x[j]=y
        for k in sorted(basis,reverse=True):
            v=basis[k]
            x[k]=(v[-1]-sum(v[j]*x[j] for j in range(k+1,rank)))%p
        yield x

def process(pp,logs,jets):
    p=pp;rank=len(logs[0]);dim=rank+1;M=p*p
    counts=Counter();hist=Counter();out=[]
    for r,ds in sorted(jets.items()):
        groups=sorted(ds,key=lambda i:(len(ds[i]),i))
        assert len(groups)==len(logs)
        counts['directions']+=1
        counts['residue_tuples']+=math.prod(len(ds[i]) for i in groups)
        def visit(h,basis,rows):
            if h<len(groups):
                i=groups[h]
                for row in ds[i]:
                    v,c,d,e,mu=row
                    a=[d*z%p for z in logs[i-1]]+[p-1,(d*mu-c)%p]
                    nx=basis_add(basis,a,dim,p)
                    if nx is not None:visit(h+1,nx,rows+[(i,row,a[:-1])])
                return
            size=p**(dim-len(basis));counts['first_coefficients']+=size;hist[(r,size)]+=1
            if size>1000000: raise RuntimeError(("large non-transverse disk",r,size))
            for sol in solutions(basis,dim,p):
                m=sol[:-1];t=sol[-1];nb={}
                for i,(_,c,d,e,mu),a in rows:
                    u=sum(z*w for z,w in zip(logs[i-1],m))-mu
                    val=(c+d*u+p*e*u*u-t)%M
                    assert val%p==0
                    nb=basis_add(nb,a+[(-val//p)%p],dim,p)
                    if nb is None:break
                if nb is None:continue
                counts['second_coefficients']+=1
                out.append(dict(direction=r,ordinates=[z[1][0] for z in sorted(rows)],
                                m=m,rank=len(basis)-1,next=next(solutions(nb,dim,p))[:-1]))
        visit(0,{},[])
    return dict(rank=rank,counts=dict(counts),prime=p,
                first_histogram=[[r,s,n] for (r,s),n in sorted(hist.items())],survivors=out)

if __name__=='__main__':
    path=Path(sys.argv[1])
    ll=defaultdict(list);jj=defaultdict(lambda:defaultdict(lambda:defaultdict(list)));pr={}
    for line in path.read_text().splitlines():
        if line.startswith('ELOG '):
            k,i,root,n,L=ast.literal_eval(line[5:]);assert i==len(ll[k])+1;ll[k].append(L)
        if line.startswith('QJET '):
            k,i,r,*row=ast.literal_eval(line[5:]);jj[k][r][i].append(row)
        if line.startswith('DIRECTIONS '):
            k,p,d,n=ast.literal_eval(line[11:]);assert len(ll[k])==d and len(jj[k])==n;pr[k]=p
    print(json.dumps({k: process(pr[k],ll[k],jj[k]) for k in sorted(ll)},indent=2))
