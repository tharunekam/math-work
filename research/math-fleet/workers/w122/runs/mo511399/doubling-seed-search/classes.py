"""Generate square classes and CRT roots for the transposed doubling-family search."""
from argparse import ArgumentParser
from math import gcd,isqrt,prod
from sympy import factorint,isprime
import sys
p=ArgumentParser()
p.add_argument('max_x',type=int)
p.add_argument('max_v',type=int)
args=p.parse_args()
streams=candidates=0
for x in range(1,args.max_x+1):
    support=(x+1)*(x*x+3*x+1)
    fs=factorint(support)
    assert prod(int(q)**e for q,e in fs.items())==support and all(isprime(q) for q in fs)
    ds=[1]
    for q in fs:
        if gcd(4*x,int(q))==1:
            ds += [d*int(q) for d in ds]
    M=4*x
    table={}
    for t in range(M):
        table.setdefault(t*t%M,[]).append(t)
    for d in sorted(ds):
        residues=table.get(pow(d,-1,M),[])
        limit=isqrt((M*(args.max_v+1)+1)//d)
        for t in residues:
            assert (d*t*t-1)%M==0
            if t==0:t=M
            while d*t*t<2*M+1:t+=M
            if t>limit:continue
            streams+=1
            candidates+=1+(limit-t)//M
            print(x,d,t,limit)
print('streams',streams,'candidates',candidates,file=sys.stderr)
