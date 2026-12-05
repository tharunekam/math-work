"""Independent decimal-interval and direct Pell checks of saved logarithmic certificates."""
import argparse,json
from collections import Counter
from decimal import Decimal as D,localcontext,ROUND_FLOOR,ROUND_CEILING,getcontext
from math import isqrt,gcd,prod
from functools import lru_cache
from pathlib import Path
from sympy import divisors
getcontext().prec=230

def down(f):
    with localcontext(rounding=ROUND_FLOOR):return f()
def up(f):
    with localcontext(rounding=ROUND_CEILING):return f()
def ln(q):return D(q).ln().next_minus(),D(q).ln().next_plus()
def root(q):return D(q).sqrt().next_minus(),D(q).sqrt().next_plus()
@lru_cache(None)
def al(y):
    a,b=root(y);c,d=root(y+1)
    return ln(down(lambda:a+c))[0],ln(up(lambda:b+d))[1]
def frac(a,b):return down(lambda:a[0]/b[1]),up(lambda:a[1]/b[0])
def verify(record):
    a,b,c=record['abc']
    c=record['c'];x,z=record['marks'];y,z=c*x,c*z
    K=record['K']
    if record['method']=='log':
        tau=frac(al(y),al(z))
        ly,lz=ln(y),ln(z)
        mu=frac((down(lambda:(lz[0]-ly[1])/2),up(lambda:(lz[1]-ly[0])/2)),al(z))
        p,q,M,n=map(D,[record['p'],record['q'],record['M'],record['mu_nearest']])
        err=max(abs(down(lambda:q*tau[0]-p)),abs(up(lambda:q*tau[1]-p)))
        l,h=down(lambda:q*mu[0]-n),up(lambda:q*mu[1]-n)
        assert l*h>0 and max(abs(l),abs(h))<D('0.5')
        eps=down(lambda:min(abs(l),abs(h))-up(lambda:M*err))
        assert eps>D('0.001') and 4**K>3000*int(q) and M==(10**18*(32*(z.bit_length()+1))**3)**2
    else:
        A=y*(1+y);B=z*(1+z);g=gcd(A,B);p=isqrt(A//g);q=isqrt(B//g)
        assert A==p*p*g and B==q*q*g
        norm=abs(q*q*(1+y)-p*p*(1+z));assert norm==record['norm'] and 2**(K-2)>norm
    # Rebuild denominator powers by multiplication in Q(sqrt(y),sqrt(y+1)).
    # Odd powers always have integer denominator. Even powers need y+1 square.
    hits=[];p=0;q=1
    for k in range(1,K+1):
        # q means U_(k-1)(sqrt(y+1)) with its sqrt(y+1) factor removed at even k.
        if k%2:
            h=q;next_q=2*q-p
        else:
            base=isqrt(y+1);h=q*base if base*base==y+1 else None
            next_q=2*(y+1)*q-p
        if h is not None and isqrt((1+z)*(1+z*h*h))**2==(1+z)*(1+z*h*h):hits.append(h)
        p,q=q,next_q
    assert hits==record['multipliers'],(y,z,hits,record['multipliers'])
    lower=[]
    for h in divisors(c):
        if h>1 and c%(h*h)==0:
            dst=c//(h*h)
            if all(isqrt((1+c*x)*(1+dst*x))**2==(1+c*x)*(1+dst*x) for x in record['marks']):lower.append(dst)
    return lower
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('file',type=Path);args=ap.parse_args()
    rows=[json.loads(s) for s in args.file.read_text().splitlines()];stats=Counter();alternative=[]
    for row in rows:
        low=verify(row);stats[row['method']]+=1
        if low or row['multipliers']!=[1]:alternative.append(dict(abc=row['abc'],c=row['c'],marks=row['marks'],lower=low,multipliers=row['multipliers']))
    print(json.dumps(dict(rows=len(rows),modes=dict(stats),max_index=max(r['K']for r in rows),alternatives=alternative),separators=(',',':')))
