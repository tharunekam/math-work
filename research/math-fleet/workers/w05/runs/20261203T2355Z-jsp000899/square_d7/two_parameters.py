"""Exact affine and radial constraints for two distinct, partially occupied square orbits."""
from pathlib import Path
import json,sys
from functools import lru_cache
import sympy as s
from three_parameters import vars
def setup(line):
    m,lo,hi,A,B,ra,rb,_=line.split(); m,lo,hi=map(int,(m,lo,hi))
    specs=[tuple(map(int,u)) for u in (A,B)]; mat=[]
    for j,c in ((lo,2),(hi,4)):
        row=[0]*(m+1);row[j]=1;row[-1]=c;mat.append(row)
    for (a,b,c,d),rot in zip(specs,(ra,rb)):
        row=[0]*(m+1)
        for j,n in ((a,1),(b,-1),(c,-1),(d,1)):row[j]+=n
        mat.append(row);p,k=map(int,rot.split(':'))
        row=[0]*(m+1);row[a]+=p;row[d]+=p;row[k]-=1;row[-1]=2*p;mat.append(row)
    r,p=s.Matrix(mat).rref()
    if m in p:return None
    free=[k for k in range(m) if k not in p];Z=vars[:len(free)]
    L=[None]*m
    for k,v in zip(free,Z):L[k]=v
    for j,k in enumerate(p):L[k]=r[j,-1]-sum(r[j,f]*L[f] for f in free)
    eq=[s.expand((L[d]-L[a])**2+(L[c]-L[b])**2-8*(L[a]+L[d])+16) for a,b,c,d in specs]
    return L,Z,eq,specs
def inspect(line):
    out={'input':line.strip(),'branches':[]}
    base=setup(line)
    if not base:return out
    L,Z,eq,_=base;ban=[L[0]]+[y-x for x,y in zip(L,L[1:])]
    if any(z.is_nonpositive for z in ban):return out
    seen=set()
    def run(e):
        G=s.groebner(e,*Z,domain=s.QQ,order='lex');gs=tuple(p.as_expr() for p in G.polys)
        if gs in seen:return
        seen.add(gs)
        if 1 in gs or any(not G.reduce(f)[1] for f in ban):return
        for p in G.polys:
            if p.total_degree()<=1:continue
            fac=p.factor_list()[1]
            if len(fac)>1 or fac[0][1]>1:
                for f,n in fac:run(gs+(f.as_expr(),))
                return
        out['branches'].append({'dim':'finite' if G.is_zero_dimensional else 'curve','G':list(map(str,gs))})
    run(eq)
    return out
if __name__=='__main__':
    for line in Path(sys.argv[1]).read_text().splitlines():print(json.dumps(inspect(line),separators=(',',':')),flush=True)
