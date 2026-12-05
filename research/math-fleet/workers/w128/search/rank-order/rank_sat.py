"""A conditional order encoding for an increasing k-tuple with no four-term AP.

Every numeric span assumption comes from an explicitly supplied *shorter*
interval bound. The candidate bound at n is never used by the encoding.
"""
import argparse
from pathlib import Path

def negate(literal):
    return not literal if isinstance(literal,bool) else -literal

class Formula:
    def __init__(self):
        self.n=0
        self.clauses=[]
    def new(self):
        self.n+=1
        return self.n
    def add(self,*xs):
        if any(x is True for x in xs): return
        group={x for x in xs if x is not False}
        if any(-x in group for x in group):return
        self.clauses.append(sorted(group,key=lambda x:(abs(x),x)))
    def write(self,path):
        with path.open('w') as f:
            print('p cnf',self.n,len(self.clauses),file=f)
            for c in self.clauses:print(*c,0,file=f)

def encode(n,k,prior,prefix=(),reflect=True):
    f=Formula()
    span=[0]+[next((w-1 for w in range(1,n) if prior[w]>=t),n-1) for t in range(1,k+1)]
    domain=[(span[r+1],n-1-span[k-r]) for r in range(k)]
    z=[f.new() for _ in range(n)]
    thresholds={}
    owners=[[] for _ in range(n)]
    def le(r,x):
        a,b=domain[r]
        if x<a:return False
        if x>=b:return True
        return thresholds[r,x]
    if any(a>b for a,b in domain):
        f.add()
        return f
    for r,(a,b) in enumerate(domain):
        for x in range(a,b):thresholds[r,x]=f.new()
        for x in range(a,b+1):
            old,new=le(r,x-1),le(r,x)
            f.add(negate(old),new)
            at=f.new()
            owners[x].append(at)
            f.add(-at,negate(old))
            f.add(-at,new)
            f.add(old,negate(new),at)
            f.add(-at,z[x])
    for x in range(n):f.add(-z[x],*owners[x])
    for r in range(k):
        for s in range(r+1,k):
            sep=span[s-r+1]
            a,b=domain[s]
            for x in range(a,b+1):f.add(negate(le(s,x)),le(r,x-sep))
    if reflect and k>2 and prior[n-1]<k:
        f.add(le(0,0))
        f.add(negate(le(k-1,n-2)))
        for x in range(domain[1][0],domain[1][1]+1):
            f.add(le(1,x-1),le(k-2,n-1-x))
    for r,x in enumerate(prefix):
        f.add(le(r,x))
        f.add(negate(le(r,x-1)))
    for d in range(1,(n-1)//3+1):
        for a in range(n-3*d):f.add(*[-z[a+j*d] for j in range(4)])
    return f

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('n',type=int);p.add_argument('k',type=int);p.add_argument('dest',type=Path)
    p.add_argument('--prefix',nargs='*',type=int,default=[])
    p.add_argument('--bounds',type=Path,default=Path(__file__).parent.parent/'targets.tsv')
    a=p.parse_args()
    bounds=dict(tuple(map(int,r.split())) for r in a.bounds.read_text().splitlines())
    f=encode(a.n,a.k,{i:v for i,v in bounds.items() if i<a.n},a.prefix)
    f.write(a.dest)
    print('variables',f.n,'clauses',len(f.clauses))
