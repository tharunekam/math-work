"""Independent large-height replay by walking Farey neighbors in dyadic denominator bands."""
from fractions import Fraction as Q
from math import isqrt
import json,sys
from third import HERE,corpus,uniform_bound,point


def center(B,C,limit):
    D=C-B
    den=1<<(2*limit.bit_length()+30)
    lo=den;hi=(1+C//D)*den
    # The positive root is <1+C/D. Equation also equals D z^3(z+2)/(2z+1)=C.
    while hi-lo>1:
        m=(lo+hi)//2
        z=D*m**4+2*D*den*m**3-2*C*den**3*m-C*den**4
        if z<0:lo=m
        else:hi=m
    return Q(hi,den)


def replay(ratio,maxr):
    B,C=ratio.as_integer_ratio();D=C-B;K,*_=uniform_bound(B,C)
    lim=3*maxr+1;middle=center(B,C,lim);m,n=middle.as_integer_ratio()
    bands=0;visited=0;maxscale=0;hits=[]
    lower=1
    while lower<=lim:
        bands+=1;upper=min(2*lower-1,lim);d2=lower*lower
        p,q=middle.limit_denominator(upper).as_integer_ratio()
        def inside(P,Q0):
            return abs(n*P-m*Q0)*d2<=(K+1)*n*Q0
        def visit(P,Q0):
            nonlocal visited,maxscale
            if Q0<lower or P<=Q0:return
            visited+=1
            h4=D*P**4+2*D*P**3*Q0-2*C*P*Q0**3-C*Q0**4
            h2=12*(-D*P**2+2*B*P*Q0+C*Q0**2)
            h1=16*((2*B-C)*Q0+(B+C)*P)
            assert h4
            maxg=min(lim//Q0,isqrt((abs(h2)+abs(h1))//abs(h4)))
            maxscale=max(maxscale,maxg)
            for g in range(1,maxg+1):
                err=h4*g**3+h2*g
                if abs(err)!=abs(h1):continue
                for e in (-1,1):
                    if err+e*h1:continue
                    R,S=g*Q0,g*P
                    if (R-e)%3 or (S-e)%3:continue
                    r,s=(R-e)//3,(S-e)//3
                    if 34<r<=maxr and s>r:hits.append(point(r,s,e,B,C))
        if inside(p,q):
            visit(p,q)
            for direction in (-1,1):
                # Adjacent reduced fraction with largest denominator satisfying determinant +/-1.
                residue=(-direction*pow(p,-1,q))%q
                v=upper-(upper-residue)%q
                u=(p*v+direction)//q
                a,b=p,q
                while inside(u,v):
                    visit(u,v)
                    k=(upper+b)//v
                    a,b,u,v=u,v,k*u-a,k*v-b
        lower*=2
    return dict(shape=str(ratio),dyadic_bands=bands,visited_reduced_fractions=visited,
                maximum_integer_scale_bound=maxscale,hits=hits)

if __name__=='__main__':
    n=10**int(sys.argv[1])
    for r in corpus():print(json.dumps(replay(r,n)),flush=True)
