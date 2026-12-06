"""Generate CRT Sidon sets and check their ordered differences modulo p(p-1)."""
from pathlib import Path
from math import isqrt
import argparse
from singer import factors

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def ruler(p):
    assert prime(p)
    divisors=factors(p-1)
    g=next(a for a in range(2,p) if all(pow(a,(p-1)//d,p)!=1 for d in divisors))
    mod=p*(p-1)
    marks=sorted(i+(p-1)*((i-pow(g,i,p))%p) for i in range(p-1))
    assert len({(x-y)%mod for x in marks for y in marks if x!=y})==(p-1)*(p-2)
    return mod,g,marks

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("targets",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    sizes=[int(t.split()[0]) for t in args.targets.read_text().splitlines()]
    with args.output.open("w") as dest:
        for p in range(min(sizes)+1,max(sizes)+74):
            if prime(p) and any(m<=p-1<=m+72 for m in sizes):
                mod,g,marks=ruler(p)
                print("Ruzsa",p,mod,len(marks),*marks,file=dest)
