"""Check the four elliptic quotient rank floors by direct finite-field counts."""
from collections import Counter
from functools import lru_cache
from math import gcd
from pathlib import Path
import json
from sympy import primerange

here=Path(__file__).resolve().parent

@lru_cache(None)
def roots(p):
    return Counter(n**3%p for n in range(p))


def count(p,d,prod):
    c=roots(p)
    if prod:
        a,b=d
        return c[1]+sum(c[t*(t+a)*(t+b)%p] for t in range(p))
    return c[1]+sum(c[(u**3+d)%p] for u in range(p))


def main():
    strips=json.loads((here/'strips.json').read_text())
    offsets=sorted(set(tuple(r['offsets']) for r in strips if not r['old']))
    histogram=Counter()
    for a,b in offsets:
        row=[]
        for i,d in enumerate((a,b,b-a,(a,b))):
            upper=0
            cert=[]
            for p in primerange(7,2000):
                if (a*b*(a-b) if i==3 else d)%p==0:
                    continue
                n=count(p,d,i==3)
                new=gcd(upper,n)
                if new!=upper:
                    cert.append((p,n))
                    upper=new
                if upper<=3:
                    break
            assert upper<=3
            row.append((upper,cert))
        print(json.dumps([a,b,row],separators=(',',':')))
        histogram[tuple(x[0] for x in row)]+=1
    import sys
    print('torsion upper bound tuples',sorted(histogram.items()),file=sys.stderr)

if __name__=='__main__':
    main()
