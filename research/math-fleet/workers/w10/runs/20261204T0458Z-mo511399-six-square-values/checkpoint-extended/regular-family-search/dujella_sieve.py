"""Exact progression sieve for (a,3a+1,24a²+12a+1), at selected Pell parameters."""
import argparse
from math import isqrt, prod
from sympy import factorint
from sympy.ntheory.residue_ntheory import sqrt_mod
from dujella_pell import parameters

def run(p,xmax):
    a=(p*p-1)//6;b=3*a+1;c=24*a*a+12*a+1
    q=isqrt((3*p*p+5)//2)
    assert 6*a+1==p*p and 3*p*p+5==2*q*q
    # b-a=2a+1, c-a=(3a+1)(8a+1).
    primes=sorted(set().union(*(factorint(n) for n in [2*a+1,3*a+1,8*a+1])))
    ds=[1]
    for h in primes:ds += [h*d for d in ds if h*d<=a*xmax+1]
    mods=[64,63,65,11,17,19,23,29,31]
    masks=[]
    for M in mods:
        squares={i*i%M for i in range(M)}
        masks.append(tuple(((a*x+1)*(b*x+1)*(c*x+1))%M in squares for x in range(M)))
    found=set();considered=0; filtered=0; active=0
    for d in ds:
        # At a candidate x, ax+1=d u² and therefore u²=d⁻¹ (mod a).
        residues=sqrt_mod(pow(d,-1,a),a,all_roots=True)
        active+=bool(residues)
        upper=isqrt((a*xmax+1)//d)
        for r in residues:
            for u in range(r,upper+1,a):
                x=(d*u*u-1)//a
                if x<=0:continue
                considered+=1
                if not all(mask[x%m] for m,mask in zip(mods,masks)):continue
                filtered+=1
                v=(a*x+1)*(b*x+1)*(c*x+1)
                if isqrt(v)**2==v:found.add(x)
    baseline=[2,3,8,288*a*a+192*a+26]
    assert all(isqrt(v:=(a*x+1)*(b*x+1)*(c*x+1))**2==v for x in baseline)
    assert set(x for x in baseline if x<=xmax)<=found
    witnesses=sorted(found|set(baseline))
    print(p,a,b,c,xmax,len(ds),active,considered,filtered,len(witnesses),*witnesses,flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('xmax',type=int); parser.add_argument('curves',type=int)
    args=parser.parse_args()
    for p in parameters(10)[:args.curves]:run(p,args.xmax)
