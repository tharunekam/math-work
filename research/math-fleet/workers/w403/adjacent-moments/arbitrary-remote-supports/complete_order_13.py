"""Exact rational completion of the two 60-bit thirteen-mark frontiers."""
from fractions import Fraction as F
from math import factorial
import json

rows=[(1894909,39,83889443001335942),(2215015,39,148621055482974272)]
E=144
BITS=280
U=1<<BITS


def moment(d,es):
    cs=[1]
    for e in es:
        cs.append(0)
        for i in range(len(cs)-1,0,-1):
            cs[i]+=cs[i-1]<<e
    return sum(c*factorial(d+i-1)//factorial(d-1) for i,c in enumerate(cs))


def normal(m,es):
    cs=[F(1)]
    for e in es:
        cs.append(F())
        for i in range(len(cs)-1,0,-1):
            cs[i]+=cs[i-1]/(1<<e)
    d=1;s=F(1)
    for i in range(1,len(cs)):
        d*=m-i+1
        s+=cs[i]/d
    return s


def decode(target):
    es=[]
    while (delta:=target-moment(1,es)):
        e=(abs(delta)&-abs(delta)).bit_length()-1
        if e>E:break
        es.append(e)
    return es


def verify():
    lower=upper=U
    out=[]
    for j in range(2,rows[-1][0]+1):
        l,u=lower*j,upper*j
        shift=l.bit_length()-1-BITS
        lower=l>>shift;upper=(u+(1<<shift)-1)>>shift
        for m,k,mask in rows:
            if j!=m:continue
            base=[i for i in range(1,61) if mask>>i&1]
            assert len(base)==12
            # If its last exponent were <=E, the full m-mark ordinary monomial already wins.
            assert m*(m+1)//2 > sum(base)+E+50
            ordinary=decode(moment(3,base))
            a=normal(m,ordinary)
            c=F(factorial(15),1<<(k+1))*normal(15,base)
            lo=F(lower,U)*a
            hi=F(upper,U)*(a+F(4,m*(1<<E)))
            target_hi=c+F(4*factorial(15),(1<<(k+1))*15*(1<<E))
            assert hi<c or lo>target_hi
            margin=max(c-hi,lo-target_hi)
            out.append(dict(ordinary=m,phase=k,exceptional_base=base,ordinary_prefix=ordinary,
                            precision=BITS,prefix_precision=E,separation_units=(margin*U).__floor__()))
    return out


if __name__=='__main__':print(json.dumps(verify(),sort_keys=True,indent=2))
