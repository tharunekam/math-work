"""Intersect common directions through third order in the residue field."""
import ast
import itertools
import json
import sys
from collections import Counter, defaultdict
from pathlib import Path

p=449
M=p*p
jets=defaultdict(lambda:defaultdict(list))
logs=[]
controls=[]
for line in Path(sys.argv[1]).read_text().splitlines():
    if line.startswith('LOG '): logs.append(ast.literal_eval(line[4:]))
    if line.startswith('CONTROL ['): controls.append(ast.literal_eval(line[8:]))
    if line.startswith('JET '):
        i,r,*row=ast.literal_eval(line[4:])
        jets[r][i].append(row)
g=[z[3] for z in logs]
rank=len(g[0])
assert [r[0] for r in logs]==[1,2,3,4,5,6]
for i,root,order,_ in logs:
    rows=[r for d in jets.values() for r in d.get(i,[])]
    assert len({tuple(r[:2]) for r in rows})==len(rows)==order
def transform(A):
    """Prepare row operations on the fixed matrix and every target vector."""
    n=len(A);ncols=len(A[0])
    w=[[v%p for v in row]+[int(i==j) for j in range(n)] for i,row in enumerate(A)]
    piv=[]
    for j in range(ncols):
        k=len(piv)
        t=next((h for h in range(k,n) if w[h][j]),None)
        if t is None: continue
        w[k],w[t]=w[t],w[k]
        w[k]=[v*pow(w[k][j],-1,p)%p for v in w[k]]
        for h in range(n):
            if h!=k and w[h][j]:
                m=w[h][j]
                w[h]=[(x-m*y)%p for x,y in zip(w[h],w[k])]
        piv.append(j)
    return w,piv
def rref_solutions(w,piv,b):
    ncol=len(w[0])-len(w);k=len(piv)
    rhs=[sum(t*v for t,v in zip(row[ncol:],b))%p for row in w]
    if any(rhs[k:]):return
    free=[j for j in range(ncol) if j not in piv]
    for z in itertools.product(range(p),repeat=len(free)):
        x=[0]*ncol
        for j,v in zip(free,z):x[j]=v
        for h,j in enumerate(piv):
            x[j]=(rhs[h]-sum(w[h][f]*v for f,v in zip(free,z)))%p
        yield x

assert len(transform(g)[1])==rank
count=Counter()
surv=[]
for r,ds in sorted(jets.items()):
    if len(ds)!=6:continue
    count['common_directions']+=1
    for pt in itertools.product(*(ds[i] for i in range(1,7))):
        count['residue_tuples']+=1
        a=[[row[3]*x%p for x in L] for row,L in zip(pt,g)]
        c=[(row[2]-row[3]*row[5])%p for row in pt]
        aa=[[t-u for t,u in zip(v,a[0])] for v in a[1:]]
        b=[c[0]-v for v in c[1:]]
        w,piv=transform(aa);k=len(piv)
        candidates=rref_solutions(w,piv,b)
        for m in candidates:
            count['first_coefficients']+=1
            digits=[]
            for row,L in zip(pt,g):
                u=(sum(x*y for x,y in zip(m,L))-row[5])%M
                value=(row[2]+row[3]*u+p*row[4]*u*u)%M
                digits.append(value)
            assert all((v-digits[0])%p==0 for v in digits)
            b2=[(digits[0]-v)//p%p for v in digits[1:]]
            mm=next(rref_solutions(w,piv,b2),None)
            if mm is None:continue
            count['third_order_coefficients']+=1
            matches=[]
            for j,vec in [(1,[1,0]+[0]*(rank-2)),(2,[-1,2]+[0]*(rank-2))]:
                for sign in (1,-1):
                    if m==[sign*v%p for v in vec] and all(
                            row[:2]==[control[j][0],sign*control[j][1]%p]
                            for row,control in zip(pt,controls)):
                        matches.append(['P18' if j==1 else 'P6',sign])
                        if k==rank: assert mm==[(sign*v-m_i)//p%p for v,m_i in zip(vec,m)]
            surv.append(dict(direction=r,m=m,rank=k,lift=mm,matches=matches,
                             points=[row[:2] for row in pt]))
print(json.dumps(dict(prime=p,rank=rank,log_rows=logs,counts=dict(count),survivors=surv),indent=2))
