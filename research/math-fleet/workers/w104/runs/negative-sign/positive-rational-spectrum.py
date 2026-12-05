"""Compute both arithmetic characters of the positive-fraction primitive family."""
import importlib.util
import json
import math
import sys
from pathlib import Path
here=Path(__file__).resolve().parent

def load(name,filename):
    spec=importlib.util.spec_from_file_location(name,here/filename)
    out=importlib.util.module_from_spec(spec);spec.loader.exec_module(out)
    return out
neg=load("negative_rational","negative-rational-periods.py")
sign=neg.sign
sp=sign.sp
V,Y=sign.V,sign.Y

def subset_sign(a,b):
    c=(b-1)//2
    ids=list(range(1,c+1))
    perm=[min(2*x%b,(-2*x)%b) for x in ids]
    return int((sum(perm[j]<perm[i] for i in range(c) for j in range(i+1,c)) +
                c*int(a%8 in (3,5)))%2)

def solve(a,b):
    h=(b-a)//2
    assert a>1 and a<b and math.gcd(a,b)==1 and math.gcd(a-1,b-1)==2 and h>1
    sa=neg.sqrt_bits(neg.dickson(a)>>1)
    sb=neg.sqrt_bits(neg.dickson(b)>>1)
    N=neg.power(sa,b)<<h;Q=neg.power(sb,a)
    K=a*((b-1)//2)
    assert N.bit_length()==Q.bit_length()==K+1
    coeff=[((N>>i)&1)+Y*((Q>>i)&1) for i in range(K+1)]
    E=sum(coeff[i]*V**(i//2) for i in range(0,K+1,2))
    O=sum(coeff[i]*V**(i//2) for i in range(1,K+1,2))
    k,l=K//2,(K-1)//2
    pad=(coeff[-1]**(int(k-sp.degree(E,V))+int(l-sp.degree(O,V))))
    root=sp.Poly(pad*sp.resultant(E,O,V),Y,domain=sp.ZZ)
    disc=sp.Poly(sp.discriminant(sum(coeff[i]*V**i for i in range(K+1)),V),Y,domain=sp.ZZ)
    diff=root*root-disc
    assert all(int(z)%4==0 for z in diff.all_coeffs())
    n=sum(1<<i for (i,),z in diff.terms() if (int(z)//4)%2)
    c=sign.as_constant(n,sign.packed_mod2(root))
    if c is not None:assert c==subset_sign(a,b)
    flip=(sb>>1)&1
    assert flip==int(b%8 in (3,5))
    return dict(a=a,b=b,degree=K,tag_constant=c,flip_constant=flip,even_maximum=2*K,
                odd_maximum=2*K-(4 if c==1 else 2*flip))

if __name__=='__main__':
    limit=int(sys.argv[1]) if len(sys.argv)>1 else 37
    print(json.dumps([solve(a,b) for b in range(7,2*limit//3+4,2) for a in range(3,b,2)
                      if a*((b-1)//2)<=limit and b-a>2 and math.gcd(a,b)==1 and math.gcd(a-1,b-1)==2],indent=2))
