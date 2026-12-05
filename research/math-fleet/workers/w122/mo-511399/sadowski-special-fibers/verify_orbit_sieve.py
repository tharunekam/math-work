"""Replay a complete obstruction to positive inputs using one integral Pell unit."""
from math import gcd,isqrt
from flint import fmpz
from sympy import factorint
from long_norm_check import checked_records
from stream_unit import stream_unit

def replay(r, allow_survivors=False, solver=checked_records):
    survivors=r['surviving']
    assert allow_survivors or not survivors
    assert sorted(set(survivors))==survivors
    excluded=[row[0] for row in r['proof']]
    assert excluded==sorted(set(excluded))
    assert sorted(excluded+survivors)==list(range(r['seeds']))
    abc,ds,D=r['abc'],r['squarefree'],r['D'];i,j=r['pair'];a,b=abc[i],abc[j]
    q=abc[i]*abc[j]*ds[3-i-j];assert q%D==0 and isqrt(q//D)**2==q//D
    h,g,k=2*a*b,a+b,b-a;E,F,pd=stream_unit(D,r['period']);assert pd==r['period'] and E.bit_length()==r['unit_bits']
    bound=int(((fmpz(k)**2*(fmpz(E)+1))//2).isqrt());seeds={(k,0)}
    for u,v in solver(D,k,factorint(k),bound):seeds.update(((u,v),(u,-v)))
    assert len(seeds)==r['seeds']
    ordered=sorted(seeds)
    for idx,L,checks in r['proof']:
        u,v=ordered[idx]
        assert L>=1 and checks
        live=list(range(L))
        for p,order,allowed in checks:
            fac=1
            while h%(fac*p)==0:fac*=p
            M=p*fac;t=h//fac;inverse=pow(t,-1,p)
            S=[{d*x*x%p for x in range(p)} for d in ds];valid=[]
            x,y=u%M,v%M;em,fm=E%M,F%M
            for n in range(order):
                if (x-g)%fac==0:
                    reduced=(x-g)//fac*inverse%p
                    if all((1+c*reduced)%p in sq for c,sq in zip(abc,S)):valid.append(n)
                x,y=(em*x+D*fm*y)%M,(fm*x+em*y)%M
            assert (x,y)==(u%M,v%M) and valid==allowed
            if not valid:live=[];break
            assert L%order==0;ok=set(valid);live=[t for t in live if t%order in ok]
        assert not live
    return [ordered[idx] for idx in survivors] if allow_survivors else True
if __name__=='__main__':
    from pathlib import Path
    import sys,json
    for name in sys.argv[1:]:
        rec=json.loads(Path(name).read_bytes());assert replay(rec);print('REPLAYED',name,rec['seeds'],flush=True)
