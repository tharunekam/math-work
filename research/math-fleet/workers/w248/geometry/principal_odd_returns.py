"""Count all shortest odd words in the original signed and projective modular groups."""
from math import isqrt
from principal_trace_spectrum import admissible,alpha_bound_fourth,divisors,first_odd
from weighted_integral_distance import weighted_distance


def minimum_hyperbolic_endpoints(n,ell):
    H=isqrt(isqrt(alpha_bound_fourth(ell+1)+1))
    k=2
    while admissible(k*n*n-2,ell):
        for e in (-1,1):
            tr=k*n*n+2*e
            if not admissible(tr,ell):
                continue
            lo=max((-H-e+n-1)//n,k*n-(H-e)//n)
            hi=min((H-e)//n,k*n-((-H-e+n-1)//n))
            for x in range(lo,hi+1):
                y=k*n-x
                d=x*y+e*k
                if not d:
                    continue
                for f in divisors(abs(d)):
                    if n*f>H or n*abs(d//f)>H:
                        continue
                    for q in (-f,f):
                        r=d//q
                        if not (x%2 or y%2 or q%2 or r%2):
                            continue
                        M=(e+n*x,n*q,n*r,e+n*y)
                        dist,(p,w)=weighted_distance(M)
                        if dist!=ell:
                            continue
                        assert w%2==0 and dist%2==1
                        yield M,e,p,w//2
        k+=2


def shortest_returns(n):
    result=first_odd(n)
    if result is None:
        return None
    ell=result['odd_girth']
    # At the parabolic tie, only T^n and T^-n realize their cyclic minimum.
    projective=signed=2 if result['parabolic_tie'] else 0
    matrices=0
    for _,_,p,w in minimum_hyperbolic_endpoints(n,ell):
        projective+=p
        signed+=w
        matrices+=1
    result.update(integer_hyperbolic_endpoints=matrices,projective_minimum_returns=projective,
                  signed_minimum_returns=signed,first_horizontal_radius=(ell-1)//2)
    return result


if __name__=='__main__':
    import json,sys
    for arg in sys.argv[1:]:
        print(json.dumps(shortest_returns(int(arg)),separators=(',',':')),flush=True)
