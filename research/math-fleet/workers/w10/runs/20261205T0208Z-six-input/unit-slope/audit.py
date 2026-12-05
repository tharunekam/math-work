"""Validate an incidence ledger and compare the entire small box to direct squares."""
from collections import Counter
from hashlib import sha256
from math import isqrt
from pathlib import Path
import argparse, json
import subprocess

def direct(b, c, x):
    value=(x+1)*(b*x+1)*(c*x+1)
    return isqrt(value)**2 == value

def audit(path, bmax, xmax, cmax, threshold, brute=False):
    seen=set()
    rich={}
    total=regular=0
    declared={}
    for line in path.read_text().splitlines():
        role,*nums=line.split()
        b,c,*data=map(int,nums)
        assert 2<=b<=bmax
        if role=='M':
            assert b<c<=cmax and (b,c) not in rich
            assert len(data)>=threshold and data==sorted(set(data))
            assert all(1<=x<=xmax and direct(b,c,x) for x in data)
            rich[b,c]=data
        else:
            assert role=='B' and b not in seen and len(data)==2
            seen.add(b); total+=c+data[0]; regular+=data[0]; declared[b]=data[1]
            assert data[0]==max(0,min(xmax,(cmax-b-1)//b))
    assert seen==set(range(2,bmax+1))
    counts=Counter(b for b,c in rich); assert all(counts[b]==declared[b] for b in seen)
    if brute:
        exact={}; hits=0
        for b in range(2,bmax+1):
            for c in range(b+1,cmax+1):
                marks=[x for x in range(1,xmax+1) if direct(b,c,x)]
                hits+=len(marks)
                if len(marks)>=threshold: exact[b,c]=marks
        assert total==hits and exact==rich
    return dict(B=bmax,X=xmax,C=cmax,threshold=threshold,incidences=total,regular=regular,rich_count=len(rich),
                rich_histogram=dict(sorted(Counter(map(len,rich.values())).items())),
                five_or_more=[dict(abc=[1,b,c],marks=m) for (b,c),m in rich.items() if len(m)>=5],
                ledger_sha256=sha256(path.read_bytes()).hexdigest(),comparison=('all products' if brute else 'all listed rich marks and regular counts'))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('ledger',type=Path)
    for key in ('B','X','C','threshold'):p.add_argument(key,type=int)
    p.add_argument('--brute',action='store_true');t=p.parse_args()
    print(json.dumps(audit(t.ledger,t.B,t.X,t.C,t.threshold,t.brute),indent=2))
