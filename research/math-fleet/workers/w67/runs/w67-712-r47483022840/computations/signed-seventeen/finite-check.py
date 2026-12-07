"""Unoriented signed 4-point flags at the exact F17=380 endpoint."""
from itertools import combinations, permutations, product
from collections import Counter
from math import comb
from functools import lru_cache
from fractions import Fraction
from array import array
from pathlib import Path
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import numpy as np,sys,json,gzip
P=Path(__file__).resolve().parent
@lru_cache(None)
def orders(c,mark):
    k=range(len(c));rest=[i for i in k if i not in mark];colors=sorted(c[i] for i in rest)
    return [mark+p for p in permutations(rest) if [c[i] for i in p]==colors]
def key(c,t,x,vs,mark=()):
    mark=tuple(vs.index(k) for k in mark)
    return min((tuple(c[vs[a]] for a in p),
                tuple(t[tuple(sorted((vs[i],vs[j])))] for i,j in combinations(p,2)),
                tuple(x[tuple(sorted((vs[i],vs[j],vs[k])))] for i,j,k in combinations(p,3)) )
               for p in orders(tuple(c[i] for i in vs),mark))
def flags(n):
    vs=tuple(range(n));pairs=tuple(combinations(vs,2));tris=tuple(combinations(vs,3))
    for c in [(0,)*n,(0,)*(n-1)+(1,)]:
        seen=set();skeleta=set()
        for ts in product(*(range(3+int(c[i]+c[j]>0)) for i,j in pairs)):
            t=dict(zip(pairs,ts));sk=key(c,t,{k:0 for k in tris},vs)
            if sk in skeleta:continue
            skeleta.add(sk);domains=[]
            for a in tris:
                ds=[t[e] for e in combinations(a,2)];k=2+sum(c[i] for i in a)-sum(ds)
                allowed=[v for v in (-1,0,1) if v>=k and (min(ds)>0 or v==k)]
                domains.append(allowed)
            for xs in product(*domains):
                x=dict(zip(tris,xs))
                if n==4 and (all(v==1 for v in xs) or sum(ts)+sum(xs)<5+2*sum(c)):continue
                ky=key(c,t,x,vs)
                if ky in seen:continue
                seen.add(ky);yield c,t,x,ky
class Model:
    def __init__(self):
        self.ids={};self.rhs=[];self.ri=array('i');self.ci=array('i');self.val=array('i');self.obj=[];self.col=-1
    def idx(self,k):
        if k not in self.ids:self.ids[k]=len(self.rhs);self.rhs.append(0)
        return self.ids[k]
    def put(self,k,value):
        if value:self.ri.append(self.idx(k));self.ci.append(self.col);self.val.append(value)
    def target(self,k,v):self.rhs[self.idx(k)]=v
    def solve(self):
        A=coo_matrix((self.val,(self.ri,self.ci)),shape=(len(self.rhs),self.col+1)).tocsr();A.sum_duplicates();A.eliminate_zeros()
        print('matrix',A.shape,A.nnz,flush=True)
        dual={};exec((P/'dual.py').read_text(),dual)
        filename=P/'finite-dual.json'
        if not filename.exists():
            sparse=dual['certificate'](A,self.rhs,[self.ids['total',n] for n in (1,2,3,4)])
            filename.write_text(json.dumps(sparse,separators=(',',':'))+'\n')
        sparse=json.loads(filename.read_text());vec=[0]*len(self.rhs)
        for i,v in sparse:vec[i]=v
        assert dual['check'](A,self.rhs,vec)
        print('integer dual validated',len(sparse),sum(v*y for v,y in zip(vec,self.rhs)),flush=True)
def build():
    m=Model()
    for n in range(1,5):
        cnt=0;vs=tuple(range(n))
        for c,t,x,k in flags(n):
            m.col+=1;cnt+=1
            m.put(('total',n),1);m.target(('total',n),comb(17,n))
            obj=int(n==3 and x[vs]==-1);m.obj.append(obj)
            if n==1:m.put(('c',c[0]),1);m.target(('c',c[0]),16 if c[0]==0 else 1)
            if n<4:
                for z,N in enumerate((16,1)):m.put(('ex',k,z),-(N-c.count(z)))
                for a in vs:
                    old=sum(t[tuple(sorted((a,i)))] for i in vs if i!=a)
                    m.put(('Ts',key(c,t,x,vs,(a,))),-(11+13*c[a]-old))
                for i,j in combinations(vs,2):
                    old=sum(x[tuple(sorted((i,j,l)))] for l in vs if l not in (i,j))
                    role=min(key(c,t,x,vs,(i,j)),key(c,t,x,vs,(j,i)))
                    m.put(('X',role),-(9+c[i]+c[j]-t[i,j]-old))
            if n>=2:
                for a in vs:
                    rs=tuple(i for i in vs if i!=a)
                    m.put(('ex',key(c,t,x,rs),c[a]),1)
                    for i in rs:m.put(('Ts',key(c,t,x,rs,(i,))),t[tuple(sorted((a,i)))])
                    for i,j in combinations(rs,2):
                        role=min(key(c,t,x,rs,(i,j)),key(c,t,x,rs,(j,i)))
                        m.put(('X',role),x[tuple(sorted((i,j,a)))])
        print('flags',n,cnt,flush=True)
    return m
if __name__=='__main__':build().solve()
