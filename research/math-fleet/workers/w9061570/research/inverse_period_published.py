"""Search unbounded-size decimal cofactors by bounding their multiplicative period."""
import argparse, json
from math import isqrt,prod
from pathlib import Path
from sympy import factorint, isprime
from sympy.ntheory import divisors

def parses(F,C):
    """If a decimal prefix is the encoding of F, its prime-exponent splitting is returned."""
    s=str(C)
    def parse(n,idx,last):
        if n==1:
            return [] if idx==len(s) else None
        if idx>=len(s) or s[idx]=='0':return None
        p=0
        for j in range(idx,len(s)-1):
            p=10*p+ord(s[j])-48
            if p>n:break
            if p<=last or n%p or not isprime(p):continue
            x=n;e=0
            while x%p==0:
                x//=p;e+=1
            es=str(e)
            if s.startswith(es,j+1):
                rest=parse(x,j+1+len(es),p)
                if rest is not None:return [(p,e)]+rest
        return None
    return parse(F,0,1)

def fact_divs(items):
    if not items:
        yield 1
        return
    (p,e),*rest=items
    for d in fact_divs(rest):
        t=1
        for _ in range(e+1):
            yield d*t;t*=p

def main():
    p=argparse.ArgumentParser();p.add_argument('start',type=int);p.add_argument('stop',type=int);p.add_argument('result');args=p.parse_args()
    with Path(args.result).open('w',buffering=1)as out:
        for k in range(args.start,args.stop+1):
            rep=10**k-1;fac={int(s):int(e) for s,e in json.loads(Path('published-repunit-factorizations.json').read_text())['factorizations'][str(k)].items()};assert prod(s**e for s,e in fac.items())==rep and all(isprime(s) for s in fac)
            distinct_times=[k//p for p in factorint(k)]
            lower=[10**t-1 for t in distinct_times]
            counts=[0,0,0];hits=[]
            for d in fact_divs(list(fac.items())):
                if d<100 or any(z%d==0 for z in lower):continue
                counts[0]+=1
                F=d+10
                # For a valid prefix at least one prime divides its first digits.
                # Reduction C*(-10^(L+1)) = 1 mod d determines C uniquely.
                inv=pow(10,-1,d); C=-inv%d
                for L in range(1,k+1):
                    C=C*inv%d
                    if not (10*C<d<=100*C):continue
                    counts[1]+=1
                    ps=parses(F,C)
                    if ps is None:continue
                    assert F==prod(s**e for s,e in ps)
                    assert str(C)==''.join(str(x) for pair in ps for x in pair)
                    assert (10*C*10**L+1)%d==0
                    counts[2]+=1;hits.append([F,C,L,k,ps])
            rec={'period':k,'factorization':fac,'exact_denominators':counts[0],'width_candidates':counts[1],'encodings':hits}
            print(json.dumps(rec,separators=(',',':')),file=out)
            print(k,*counts,flush=True)
if __name__=='__main__':main()
