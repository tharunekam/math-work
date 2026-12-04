"""Complete trace 3 exactly, then exclude trace 2 or solve its whole quartic."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'algebra_after7'))
from reverse_quartic import mask
from unequal_trace import fromroots, toroots, plus, neg, accepts
from sympy import primerange, symbols, Poly, integer_nthroot

def rcube(q):
    n,nok=integer_nthroot(q.numerator,3)
    d,dok=integer_nthroot(q.denominator,3)
    return F(n,d) if nok and dok else None

def finish(r,s):
    X=symbols('X')
    Z,H3,K,D=X+1,X*(X-2)**3,1-2*X,1-X
    w=r*s
    f=Poly(Z**3*w**3-3*Z*K**2*w*w+3*D*Z**2*K*w+H3*(r**3+s**3)-D*K**3,X)
    if f.is_zero:
        raise ArithmeticError("identically zero quartic")
    for x in f.ground_roots():
        x=F(x)
        if x<=0 or x==1: continue
        if min(r**3-1+x,s**3-1+x)<=0: continue
        rem=[rcube(q) for q in (x,r**3-1+x,s**3-1+x)]
        if all(rem): yield rem

def main(path):
    stats=Counter()
    tables=sorted([(p,mask(p)) for p in primerange(5,200)], key=lambda v:v[1].mean())
    for line in open(path):
        b,c,h,r=map(F,line.split())
        assert r<c and 2*b**3>c**3 and b**3<2*c**3 and h**3+c**3==r**3+b**3
        stats['rectangles']+=1
        d=c**3-b**3
        P,R=fromroots(b,c,d),fromroots(h,r,d)
        S=toroots(plus(plus(plus(P,P),P),neg(R)),d)
        if S is None or min(S)<=0 or S[1]<=c: continue
        if len(set((b,c,h,r,*S)))!=6:continue
        assert S[1]**3-S[0]**3==d
        stats['positive six-root trace-three seeds']+=1
        if not accepts(r/c,S[1]/c,tables):continue
        stats['quartics after sieve']+=1
        for vals in finish(r/c,S[1]/c):
            grid=[vals,[b/c,h/c,S[0]/c],[F(1),r/c,S[1]/c]]
            if len(set(sum(grid,[])))!=9: continue
            print('CHECK FULL GRID',grid,flush=True)
            stats['grids']+=1
    print(dict(stats), flush=True)
if __name__=='__main__': main(sys.argv[1])
