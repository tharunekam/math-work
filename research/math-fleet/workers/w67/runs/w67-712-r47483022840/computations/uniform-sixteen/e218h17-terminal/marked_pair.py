"""Necessary orbit-averaged edge and hole marginals at a fixed hole-degree profile."""
from collections import Counter
from itertools import combinations_with_replacement,product
from math import comb
from pathlib import Path
import json,sys,time,warnings
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
warnings.filterwarnings('ignore',message='Unrecognized options detected')
R=Path(__file__).resolve().parent
N,E,H=14,218,17
PAIRCAPS=json.loads((R/'marked-caps.json').read_text())
TAB={int(k):v for k,v in json.loads((R/'base.json').read_text()).items()}
def cap(n,h):
    if n<=7:return (0,0,0,1,3,7,14,22 if h==0 else 23)[n]
    if n==8:return (34,35,36)[min(h,2)]
    if n==9:return (48,50,52,54)[min(h,3)]
    return min(TAB[n][h],*([]),10**9)
def planes(n):
    hmax=min(comb(n,3),H);hull=[]
    for i in range(hmax+1):
        while len(hull)>=2:
            u,v=hull[-2:]
            if (cap(n,v)-cap(n,u))*(i-v)>(cap(n,i)-cap(n,v))*(v-u):break
            hull.pop()
        hull.append(i)
    return [(0,1,cap(n,hmax))]+[(cap(n,v)-cap(n,u),v-u,cap(n,v)*(v-u)-(cap(n,v)-cap(n,u))*v)for u,v in zip(hull,hull[1:])if cap(n,v)>cap(n,u)]
PL={k:planes(k)for k in range(4,16)}
def C(n,k):return comb(n,k)if 0<=k<=n else 0
def build(profile,subsets):
    hs,ec=profile;r=sorted(set(hs));m=len(r)
    c=[hs.count(x)for x in r];D=[E-ec[hs.index(x)]for x in r]
    kinds=[]
    for t in combinations_with_replacement(range(m),3):
        z=[t.count(i)for i in range(m)]
        size=np.prod([C(c[i],z[i])for i in range(m)])
        if size:kinds.append((t,z,int(size)))
    k=len(kinds);lo=[];up=[];eq=[];ub=[];nr=2*k
    occ=[[z[i]for _,z,size in kinds]for i in range(m)]
    def records(w):return {i:a for i,a in enumerate(w)if a}
    def add(row,x,exact=False): (eq if exact else ub).append((row,x))
    for j,(t,z,size)in enumerate(kinds):add({j:1,k+j:1},size)
    add({k+j:1 for j in range(k)},E,True)
    for i in range(m):
        add(records(occ[i]),r[i]*c[i],True)
        add({k+j:-o for j,o in enumerate(occ[i])if o},-D[i]*c[i])
    for i in range(m):
      for j in range(i,m):
        npair=c[i]*c[j] if i!=j else C(c[i],2)
        if not npair:continue
        levels=range(max(0,r[i]+r[j]-H),min(r[i],r[j])+1);cols={v:nr+a for a,v in enumerate(levels)};nr+=len(cols)
        add({a:1 for a in cols.values()},npair,True)
        pair=[z[i]*z[j]if i!=j else C(z[i],2)for _,z,size in kinds]
        q=records(pair);q.update({a:-v for v,a in cols.items()if v});add(q,0,True)
        if i==j:ordinary=[p-(c[i]-1)*o for p,o in zip(pair,occ[i])]
        else:ordinary=[p-c[j]*u-c[i]*v for p,u,v in zip(pair,occ[i],occ[j])]
        q={k+a:z for a,z in enumerate(ordinary)if z}
        q.update({a:-PAIRCAPS[str(4-int(r[i]==0)-int(r[j]==0))][H-r[i]-r[j]+v]for v,a in cols.items()})
        add(q,-E*npair)
    if subsets:
      for sub in product(*(range(x+1)for x in c)):
        n=sum(sub)
        if n<4 or n>11:continue
        choices=int(np.prod([C(x,s)for x,s in zip(c,sub)]))
        hits=[]
        for _,z,size in kinds:
            h=1
            for ci,si,zi in zip(c,sub,z):
                h*=C(ci-zi,si-zi)
                if not h:break
            hits.append(h)
        for p,q,base in PL[n]:
            row={k+j:q*x for j,x in enumerate(hits)if x}
            if p:row.update({j:-p*x for j,x in enumerate(hits)if x})
            add(row,base*choices)
    maxima=[size for _,z,size in kinds]*2
    for i in range(m):
      for j in range(i,m):
        count=c[i]*c[j] if i!=j else C(c[i],2)
        if count:maxima.extend([count]*(min(r[i],r[j])-max(0,r[i]+r[j]-H)+1))
    assert len(maxima)==nr
    return ub,eq,maxima
def matrix(rows,n):
    ii=[];jj=[];vv=[]
    for i,(a,b)in enumerate(rows):
        for j,x in a.items():ii.append(i);jj.append(j);vv.append(x)
    return coo_matrix((vv,(ii,jj)),shape=(len(rows),n)).tocsr(),np.asarray([b for a,b in rows],float)
def solve(profile,subsets):
    from scipy.sparse import hstack,vstack,csr_matrix
    u,e,M=build(profile,subsets); n=len(M)
    allr=u+e+[({i:-x for i,x in a.items()},-b)for a,b in e]
    A,b=matrix(allr,n)
    # Normalize each inequality before the numerical phase-I minimization.
    scales=np.asarray(abs(A).max(axis=1).toarray()).ravel()
    scales=np.maximum(scales,1)
    A=A.multiply((1/scales)[:,None]).tocsr()
    b=b/scales
    size=len(allr)
    aug=hstack([A,csr_matrix(-np.ones((size,1)))],format='csr')
    cost=np.r_[np.zeros(n),1]
    opts={'threads':1,'presolve':True,'dual_feasibility_tolerance':1e-8,'primal_feasibility_tolerance':1e-8}
    ans=linprog(cost,A_ub=aug,b_ub=b,bounds=(0,None),method='highs-ds',options=opts)
    if not ans.success:return {'status':'numerical','solver_status':int(ans.status),'message':ans.message}
    if ans.fun<1e-7:return {'status':'possible','optimum':float(ans.fun),'n':n,'m':size}
    weights=-ans.ineqlin.marginals/scales
    for scaling in [10**6,10**8,10**10,10**12]:
        lambdas=[(int(i),int(np.rint(scaling*weights[i]))) for i in np.flatnonzero(weights>0)if np.rint(scaling*weights[i])>0]
        z=[0]*n;rhs=0
        for i,k in lambdas:
            a,x=allr[i];rhs+=k*int(x)
            for j,v in a.items():z[j]+=k*int(v)
        lower=sum(min(v,0)*int(mx) for v,mx in zip(z,M))
        if lower>rhs:return {'status':'excluded','optimum':float(ans.fun),'lambda':lambdas,'gap':lower-rhs,'n':n,'m':size}
    return {'status':'rounding','optimum':float(ans.fun)}
if __name__=='__main__':
    profiles=json.loads((R/'pairmarked14.json').read_text())
    lane,total=map(int,sys.argv[1:3]);out=R/f'marked-pair-cert-{lane}-of-{total}.jsonl'
    done={int(json.loads(s)['i'])for s in out.read_text().splitlines()}if out.exists()else set()
    with out.open('a')as fp:
      for i in range(lane,len(profiles),total):
        if i in done:continue
        start=time.time();subsets=True
        result=solve(profiles[i],subsets);result.update(i=i,subsets=subsets,seconds=round(time.time()-start,3))
        print(json.dumps(result,separators=(',',':')),file=fp,flush=True)
