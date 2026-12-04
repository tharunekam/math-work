"""Exact rational ideals for survivors of the three-pinned-spectrum projective sieve."""
import json,sys
from collections import Counter
from itertools import combinations
from pathlib import Path
import sympy as s
vars=s.symbols('u v w t')
def setup(line):
    m,lo,hi,*tail=line.split();m,lo,hi=map(int,(m,lo,hi))
    specs=[tuple(map(int,z)) for z in tail[:3]]
    mat=[]
    for i,value in [(lo,2),(hi,4)]:
        z=[0]*(m+1);z[i]=1;z[-1]=value;mat.append(z)
    for a,b,c,d in specs:
        z=[0]*(m+1)
        for i,sign in [(a,1),(d,1),(b,-1),(c,-1)]:z[i]+=sign
        mat.append(z)
    R,P=s.Matrix(mat).rref()
    if m in P:return None
    free=[i for i in range(m) if i not in P];vn=vars[:len(free)]
    L=[None]*m
    for i,v in zip(free,vn):L[i]=v
    for h,i in enumerate(P):L[i]=R[h,-1]-sum(R[h,j]*L[j] for j in free)
    pol=[s.expand((L[d]-L[a])**2+(L[c]-L[b])**2-8*(L[a]+L[d])+16) for a,b,c,d in specs]
    return L,vn,pol,specs
def inspect(line):
    base=setup(line);out={'input':line.strip(),'branches':[]}
    if not base:return out
    L,vn,eq,_=base
    forbidden=[L[0]]+[b-a for a,b in zip(L,L[1:])]
    seen=set()
    def rec(forms):
        G=s.groebner(forms,*vn,domain=s.QQ,order='lex')
        g=tuple(p.as_expr() for p in G.polys)
        if g in seen:return
        seen.add(g)
        if 1 in g:return
        for p in forbidden:
            if not G.reduce(p)[1]:return
        for p in G.polys:
            if p.total_degree()<2:continue
            fac=p.factor_list()[1]
            if len(fac)>1 or fac[0][1]>1:
                for f,k in fac:rec(g+(f.as_expr(),))
                return
        out['branches'].append({'dim':'finite' if G.is_zero_dimensional else 'curve','G':list(map(str,g))})
    rec(eq)
    return out
if __name__=='__main__':
    for line in Path(sys.argv[1]).read_text().splitlines():print(json.dumps(inspect(line),separators=(',',':')),flush=True)
