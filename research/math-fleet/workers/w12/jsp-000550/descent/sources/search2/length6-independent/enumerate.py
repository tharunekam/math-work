"""Independent complete integer-direction search in the six-term squared-center cubics."""
from math import gcd,isqrt,lcm
from hashlib import sha256
import json
CUTOFF=10**37
DEN=1<<512

def sixth_floor(v):
    lo,hi=0,1<<(1+(v.bit_length()+5)//6)
    while hi-lo>1:
        m=(hi+lo)//2
        if m**6<=v:lo=m
        else:hi=m
    return lo

def convergents(p,q):
    p0,p1,q0,q1=0,1,1,0
    while q:
        a,r=divmod(p,q)
        p0,p1=p1,a*p1+p0
        q0,q1=q1,a*q1+q0
        yield p1,q1
        p,q=q,r

def H(u):
    return (u*u-1)*(u*u-9)*(u*u-25)

def run(a,b):
    A=sixth_floor(b*DEN**6//a)
    assert a*A**6<=b*DEN**6<a*(A+1)**6
    assert 2*A<3*DEN and CUTOFF**2<DEN
    # g^2 divides 225*(b-a). Both centers are odd.
    scales=[g for g in range(1,isqrt(225*(b-a))+1,2) if (225*(b-a))%(g*g)==0]
    conv=list(convergents(A,DEN))
    assert max(q for _,q in conv)>CUTOFF
    bands=attempts=eligible=tests=0; big=0; digest=sha256();solutions=[]
    for (pn,qn),(pp,qq)in zip(conv,conv[1:]):
        if qn>CUTOFF:break
        assert abs(pn*qq-pp*qn)==1
        assert abs(A*qn-DEN*pn)*qq<=DEN
        upper=min(CUTOFF,qq-1)
        if upper<qn:continue
        bands+=1;big=max(big,qq//qn)
        inverse=pow(pn,-1,qn) if qn>1 else 0
        for h in range(-72,73):
            res=(-h*inverse)%qn
            start=qn+res
            for q in range(start,upper+1,qn):
                attempts+=1
                p,rem=divmod(pn*q+h,qn)
                assert rem==0
                if not p>q or not(p%2 and q%2)or gcd(p,q)!=1:continue
                if abs(A*q-DEN*p)*q>71*DEN:continue
                eligible+=1
                for g in scales:
                    u,v=g*q,g*p
                    if not 7<=u<=CUTOFF:continue
                    tests+=1
                    digest.update(f'{u},{v}\n'.encode())
                    if a*H(v)!=b*H(u):continue
                    n,m=(u-7)//2,(v-7)//2
                    l1=lcm(*range(n+1,n+7));l2=lcm(*range(m+1,m+7))
                    solutions.append(dict(doubled_centers=[u,v],starts=[n,m],lcm=[l1,l2],
                                          disjoint=m>=n+6))
    solutions.sort(key=lambda s:s['doubled_centers'])
    return dict(coefficient=[a,b],approximant_denominator_bits=512,cf_bands=bands,
                maximum_successive_denominator_quotient=big,enumerated_determinant_pairs=attempts,
                reduced_odd_directions=eligible,possible_scales=scales,exact_product_tests=tests,
                ordered_test_sha256=digest.hexdigest(),solutions=solutions)


if __name__=='__main__':
    result=[run(a,b)for a,b in ((1,2),(1,5),(1,10),(2,5))]
    print(json.dumps(result,indent=2))
