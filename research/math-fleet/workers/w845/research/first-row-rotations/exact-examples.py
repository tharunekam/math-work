"""Give separate integer witnesses at the last surviving ghost-signature degrees."""
from fractions import Fraction
from math import gcd
from pathlib import Path
import json
root=Path(__file__).resolve().parent

def example(word,arcs):
    n=len(word)
    directions=sorted({Fraction(a,b) for b in range(1,n) for a in range(b+1)})
    for lower,upper in zip(directions,directions[1:]):
        slope=Fraction(lower.numerator+upper.numerator,lower.denominator+upper.denominator)
        order=sorted(range(1,n+1),key=lambda k:(slope.numerator*k)%slope.denominator)
        changes=sum(word[i-1]!=word[j-1] for i,j in zip(order,order[1:]+order[:1]))
        if changes<=2*arcs:break
    else:raise ValueError("word outside arc family")
    par=[1]+[0]*n
    for w in range(1,10):
        for k in range(w,n+1):par[k]^=par[k-w]
    raw=[1]+[1 if x=="+" else -1 for x in word]
    fixed=[0]*(n+1)
    for k in range(1,n+1):fixed[k]=k*raw[k]-sum(raw[i]*fixed[k-i] for i in range(1,k))
    b=[0]*(n+1);g=b.copy()
    def test(k):
        if k>n:return b.copy()
        z=sum(b[j]*g[k-j] for j in range(1,k))
        for v in ((-1,1) if par[k] else (0,)):
            b[k]=v;g[k]=k*v-z
            if gcd(k,210)!=1 or g[k]==fixed[k]:
                word=test(k+1)
                if word is not None:return word
    target=test(1)
    assert target is not None
    return dict(horizon=n,arcs=arcs,slope=str(slope),switches=changes,raw=word,
                target="".join("0" if x==0 else "+" if x==1 else "-" for x in target[1:]))
if __name__=="__main__":
    roots=[("+++++++----+++++++++++++++++++++++++++++++----++++++++++++++++++++",1),
           ("+++++-------+-------++++++++++++-------+-------+++++++++++++-------+--",2)]
    print(json.dumps([example(*r) for r in roots],sort_keys=True))
