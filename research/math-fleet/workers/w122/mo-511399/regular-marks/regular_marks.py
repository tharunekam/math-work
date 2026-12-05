"""List regular triples with several marks congruent to minus one modulo N."""
from collections import Counter,defaultdict
from functools import cache
from itertools import product
import json,sys
from math import isqrt,prod
from pathlib import Path
from pell_fibers import factors,records

@cache
def divisors(n):
    result=[1]
    for p,e in factors(n).items():result=[a*p**i for a in result for i in range(e+1)]
    return result

def add(n,z,roots):
    for x in divisors(z):
        N,remainder=divmod(x+1,n)
        if remainder or N<2:continue
        b=z//x
        if b<=1:continue
        c=b*N+1;f=(1+x)*(1+b*x)*(1+c*x);y=isqrt(f)
        assert y*y==f
        roots[(b,N)][n]=(x,y)

def main(maxn,maxz,output):
    roots=defaultdict(dict);zs=0
    for n in range(2,maxn+1):
        k=prod(p for p,e in factors(n).items() if e%2)
        sol=set()
        for U,V in records(4*k,n-1,factors(n-1),2*maxz+n+1):
            z,r=divmod(U-n-1,2)
            if not r and 0<z<=maxz:sol.add(z)
        if maxz<10000:
            expected={z for z in range(1,maxz+1) if isqrt(n*(z+1)*(z+n))**2==n*(z+1)*(z+n)}
            assert expected==sol,(n,expected^sol)
        for z in sorted(sol):add(n,z,roots)
        zs+=len(sol)
    sizes=Counter();count=0
    with Path(output).open('w') as fp:
        for (b,N),data in sorted(roots.items()):
            c=1+b*N;x0=N-1;y0=(1+x0)*(1+b*x0)
            assert (1+x0)*(1+b*x0)*(1+c*x0)==y0*y0
            marks=[[x0,y0],*[list(data[n]) for n in sorted(data)]];sizes[len(marks)]+=1;count+=1
            if len(marks)>=3:print(json.dumps([[1,b,c],N,marks],separators=(',',':')),file=fp)
            if len(marks)>=6:print('SIX',1,b,c,marks)
    print('n<=',maxn,'z<=',maxz,'norm instances',zs,'models',count,'histogram',dict(sorted(sizes.items())),flush=True)
if __name__=='__main__':main(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])
