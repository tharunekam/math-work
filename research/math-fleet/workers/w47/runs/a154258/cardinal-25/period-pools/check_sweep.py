"""Independently check CRT enumeration and all successive prime-count records."""
import json
from math import prod
from pathlib import Path

from sympy import isprime


def witnesses(n):
    fib=[0,1]
    while fib[-1]<n:
        fib.append(fib[-1]+fib[-2])
    result={}
    for s,a in enumerate(fib[2:],2):
        for t,b in enumerate(fib[2:],2):
            p=n-a-b*b
            if p<3:
                break
            if (a%2 or b%2) and p%2 and isprime(p):
                result.setdefault(p,[str(p),s,t])
    return [result[key] for key in sorted(result)]


def main():
    directory=Path(__file__).parent
    classes=json.loads((directory/'classes.json').read_text())
    result=[]
    for parity in (0,1):
        lines=(directory/f'direct-{parity}.log').read_text().splitlines()
        tag,pa,lo,hi,total,winner,best=lines[-1].split()
        assert tag=='summary' and int(pa)==parity
        lo,hi,total,winner,best=map(int,(lo,hi,total,winner,best))
        inputs=set()
        individual=0
        for c in classes:
            if c['parity']!=parity:
                continue
            p=[q for q,_ in c['wheel']]
            assert len(p)==len(set(p)) and all(isprime(q) and q%2 for q in p)
            m,r=int(c['modulus']),int(c['residue'])
            assert m==2*prod(p) and r%2==parity
            assert all(r%q==v for q,v in c['wheel'])
            first=lo+(r-lo)%m
            points=range(first,hi+1,m)
            assert int(c['first'])==first and int(c['count'])==len(points)
            individual+=len(points)
            inputs.update(points)
        assert len(inputs)==total
        records=[]
        for line in lines[:-1]:
            tag,v,count,tested=line.split()
            v,count,tested=map(int,(v,count,tested))
            assert tag=='minimum' and v in inputs
            ws=witnesses(v)
            assert len(ws)==count
            if records:
                assert records[-1]['count']>count and records[-1]['tested']<tested
            records.append(dict(n=str(v),count=count,tested=tested))
        assert int(records[-1]['n'])==winner and records[-1]['count']==best
        result.append(dict(parity=parity,lower=str(lo),upper=str(hi),
                           distinct_inputs=total,duplicate_memberships=individual-total,
                           winner=str(winner),minimum=best,records=records,
                           witnesses=witnesses(winner)))
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
