"""Exhaustively check all resonant crossed moves from the given finite seed range."""
import json
from math import isqrt
from extension_check import adjacent_difference, triangular_index


def cutoff(X):
    k=4
    while 625*(5**(k//3+1)-27) <= 20*X+48:
        k+=1
    return k


def check_seed(m):
    d=adjacent_difference(m)
    X,Y=8*m+1,8*d+1
    x,y=isqrt(X),isqrt(Y)
    assert x*x==X and y*y==Y
    Z,q=x*y,10**len(str(m))
    limit=cutoff(X)
    steps=0
    hits=[]
    for k in range(4,limit):
        u,v=5**k,2**(k-4)
        for s in (-1,1):
            for t in (-1,1):
                xp,yp=4*u*q*y+s*x,4*v*q*x+t*y
                mnext=(xp*xp-1)//8
                dnext=(yp*yp-1)//8
                P=2*u*u*Y+s*u*Z//q
                target=2*v*v*X+t*v*Z//q
                real_hit=adjacent_difference(mnext)==dnext
                if real_hit:
                    assert adjacent_difference(P)==target
                    hits.append(dict(k=k,s=s,t=t,next=mnext,output=dnext))
                steps+=1
    return dict(m=m,index=(x-1)//2,output_index=(y-1)//2,
                all_k_ge_excluded=limit,finite_steps_tested=steps,hits=hits)


if __name__=='__main__':
    seeds=[]
    other=0
    for i in range(200001):
        m=i*(i+1)//2
        if triangular_index(adjacent_difference(m)) is None: continue
        if str(m).startswith('5'): seeds.append(m)
        else: other+=1
    rows=[check_seed(m) for m in seeds]
    print(json.dumps(dict(seed_indices=[0,200000],lead_5_seeds=len(seeds),
                          excluded_by_units_seam=other,rows=rows),indent=2))
