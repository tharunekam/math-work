"""Rank and exact height-sieve receipts on the two smaller rank-one seeds."""
from low_index_seeds import rows,primitive_certificates,F,height
from missing_corner import enumerate_missing,minimum_degree_certificates
from missing_saturation import witnesses
from sympy import primerange
from pathlib import Path

for a,b,k,n,m in [(23,22,-8,1,2),(7,3,9,1,-3)]:
    grid=rows(a,b,k,n,m)
    assert all(height(x)<height(grid[0][1]) for x,y in grid[1:])
    d=a**3-b**3
    cap,cert=primitive_certificates(d,(12*d//(a-b),36*d*(a+b)//(a-b)),F(a**3+b**3,d))
    print("pivot index",k,"generator potential index bound",cap,"prime certificates",cert,flush=True)
    assert cert is not None
    for j in [1,2]:
        enumerate_missing(grid,j)
        D,P,Q,cap,_=minimum_degree_certificates(grid,j,False)
        path=Path(__file__).with_name(f'saturation_seed{abs(k)}_axis{j}.tsv')
        unresolved=[]
        with path.open('w') as out:
            print("ell p1 a1 b1 p2 a2 b2",file=out)
            for ell in primerange(2,cap+1):
                proof=witnesses(ell,(D,P,Q))
                if proof is None:
                    unresolved.append(ell)
                    continue
                (p,(aa,bb)),(q,(cc,dd))=proof
                assert (aa*dd-bb*cc)%ell
                print(ell,p,aa,bb,q,cc,dd,file=out)
        print("index",k,"axis",j,"unresolved saturation primes",unresolved,flush=True)
