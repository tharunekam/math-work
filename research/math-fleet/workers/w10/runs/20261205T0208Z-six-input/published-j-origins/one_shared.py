"""All heights: at most one nontrivial pair gcd among the three primitive slopes."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd
from sympy import divisors
import gzip,json
from origins import HERE,corpus,sieve


def models(B,C):
    D=C-B
    found=set()
    for A,U,V in product(divisors(D),divisors(C),divisors(B)):
        K,L,M=C//U,B//V,D//A
        # K*n - L*m = M*p, with at least two labels equal to one.
        for labels,numerator,denominator in [('m',K-M,L),('n',L+M,K),('p',K-L,M)]:
            h,t=divmod(numerator,denominator)
            if t or h<1: continue
            m,n,p=(h if labels==s else 1 for s in 'mnp')
            a,b,c=A*m*n,U*m*p,V*n*p
            if not 0<a<b<c:continue
            if (gcd(a,b),gcd(a,c),gcd(b,c))!=(m,n,p):continue
            assert gcd(m,gcd(n,p))==1 and Q(c*(b-a),b*(c-a))==Q(B,C)
            found.add((a,b,c))
    return sorted(found)


if __name__=='__main__':
    marks=sieve(32768);out={}
    with gzip.open(HERE/'one-shared.tsv.gz','wt',compresslevel=6) as fp:
        for r in corpus():
            B,C=r.as_integer_ratio()
            tally=Counter()
            for abc in models(B,C):
                x=marks(abc); tally[len(x)]+=1
                print(B,C,*abc,*x,file=fp)
            out[str(r)]=dict(tally)
    print(json.dumps(out,indent=2))
