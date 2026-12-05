"""Replay canonical classical orbit filtering on any one complete base slice."""
import csv,json,math,sys
from pathlib import Path
def inventory(m,filename):
    q=2**m
    M=q*q-1
    def normalized(d):
        return min(((d<<j)%(q-1),min((d<<j)%(q+1),(-d<<j)%(q+1))) for j in range(m))
    named={normalized(M-1)}
    if m%2:
        for j in range(1,m):
            if math.gcd(j,2*m)==2:
                for e in [2**j+1,2**(2*j)-2**j+1]:
                    named.update([normalized(e),normalized(pow(e,-1,M))])
    elif m%4==2:
        e=2**m+2**(m//2)+1
        named.update([normalized(e),normalized(pow(e,-1,M))])
    with open(filename) as f:
        rows=list(csv.DictReader(f))
    bases={int(r['subfield']) for r in rows}
    survivors={(int(r['subfield']),int(r['torus'])) for r in rows if r['verdict']=='survives'}
    expected={v for v in named if v[0] in bases}
    assert expected<=survivors,expected-survivors
    for s,r in sorted(survivors-expected):
        d=s+(q-1)*(((r-s)*pow(q-1,-1,q+1))%(q+1))
        assert normalized(d)==(s,r)
        print(s,r,d,*normalized(pow(d,-1,M)))
    print('known',sorted(expected),'other',len(survivors-expected),file=sys.stderr)
if __name__=='__main__':inventory(int(sys.argv[1]),sys.argv[2])
