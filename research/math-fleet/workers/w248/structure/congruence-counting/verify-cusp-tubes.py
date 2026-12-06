"""Exact primitive-row coverage test in the signed Cayley graph of SL2(Z/n)."""
import argparse
import csv
import json
from pathlib import Path


def admissible(n, diameter, r):
    # If k is odd, lambda^k lies strictly between V_k and V_k+1,
    # where V_k=lambda^k+(-1/lambda)^k and lambda^2=3*lambda+1.
    a,b=2,3
    for _ in range(2*r+3):
        a,b=b,3*b+a
    return diameter >= 2*r+6 and (n-1)**4 > a


def row(a,b,n):
    return min((a%n,b%n),(-a%n,-b%n))


def assess(n,D,matrices):
    r=-1
    while admissible(n,D,r+1):
        r+=1
    if r<0:
        return {'n':n,'D':D,'m':len(matrices),'r':r,'covered':0,'certificate':False}
    origin=row(0,1,n)
    reached={origin}
    new={origin}
    for _ in range(r):
        nxt={row(x,y,n) for a,b in new for x,y in ((b,-a),(a,a+b),(a,b-a))}
        new=nxt-reached
        reached.update(new)
    A=B=singles=u=0
    selected={tuple(v) for v in matrices}
    for a,b,c,d in selected:
        first=row(a,b,n) in reached
        last=row(c,d,n) in reached
        if first and last:
            raise AssertionError('long transverse tubes intersect')
        A+=last
        B+=first
        if tuple((-v)%n for v in (a,b,c,d)) not in selected:
            assert last and (a,c,d)==(n-1,0,n-1)
            singles+=1
            u+=min(b,n-b)==D-2
    assert 0 <= singles <= 4 and (n%2==0 or singles in (0,2,4)), (n,singles)
    covered=A+B
    NA=max((3*A+1)//2,(7*(A-singles)+3)//4+u,B)
    NB=max((3*B+1)//2,(7*B+3)//4,A+singles)
    lower=NA+NB+B
    assert 44*lower+61*singles >= 93*covered+44*u
    return {'n':n,'D':D,'m':len(matrices),'r':r,'covered':covered,'A':A,'B':B,
            'singles':singles,'twoBelow':u,'neighborhoodLower':lower,
            'certificate':lower>=2*len(matrices)}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('enumeration',type=Path)
    parser.add_argument('--extra',type=Path,nargs='*',default=[])
    args=parser.parse_args()
    cases={}
    for file in sorted(args.enumeration.glob('*.jsonl'))+args.extra:
        for line in file.read_text().splitlines():
            data=json.loads(line)
            if 'matrices' in data:
                n,D,X=data['n'],data['D'],data['matrices']
                assert len(X)==data['terminal']
            elif 'signed' in data and 'terminal' in data:
                n,D,X=data['n'],len(data['signed'])-1,data['terminal']
            else:
                continue
            if n<4:
                continue
            value=assess(n,D,X)
            assert n not in cases or value==cases[n]
            cases[n]=value
    with (args.enumeration/'signed-sphere-polynomials-2-1024.csv').open() as stream:
        data=csv.reader(stream);next(data)
        for r in data:
            n=int(r[0]);h=list(map(int,r[1:]))
            if n not in cases: continue
            case=cases[n]
            assert h[-1]==case['m'] and len(h)-1==case['D']
            assert h[-2]+h[-1]>=case.get('neighborhoodLower',0)
    print(json.dumps([cases[n] for n in sorted(cases)],separators=(',',':')))


if __name__ == '__main__':
    main()
