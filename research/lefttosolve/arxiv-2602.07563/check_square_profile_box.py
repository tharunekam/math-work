"""Exact winding of the saturated-square limiting profile on a right-half box.

All error radii and complex centers use integer ticks of size 2**(-BITS).
Usage: python check_square_profile_box.py 12
"""
from math import factorial, isqrt
from collections import Counter
import sys

BITS = 90
U = 1 << BITS

def ceildiv(a,b): return (a+b-1)//b
def uphyp(a,b):
    n=a*a+b*b
    h=isqrt(n)
    return h+(h*h!=n)

def tail_box(K):
    D=4*K
    while 2*(2*K)**(2*K+D+1)*U > factorial(2*K)*factorial(D+1):
        D+=1
    L=2*K
    while 3*K**L*(3*L)**K*U>factorial(L):
        L+=1
    return L,D

def bound_segment(z, w, L,D):
    # z,w endpoints in complex tick coordinates; centers are exact dyadics.
    a=(z[0]+w[0])//2
    b=(z[1]+w[1])//2
    eps=uphyp(z[0]-a,z[1]-b)
    assert (a*2,b*2)==(z[0]+w[0],z[1]+w[1])
    assert z[0]>=0 and w[0]>=0 and b>=0
    # Every segment in the first quadrant. Distance to -v along the segment
    # is at least sqrt((v+min Re)^2 + (min Im)^2).
    ma=min(z[0],w[0]); mb=min(z[1],w[1])
    weights=[None]*(L*D+1)
    def weight(v):
        if weights[v] is not None: return weights[v]
        V=v*U
        den=(a+V)**2+b*b
        f=((a*(a+V)+b*b)*U//den,b*V*U//den)
        low=isqrt(den)*isqrt((ma+V)**2+mb*mb)
        er=2+ceildiv(eps*V*U,low)
        weights[v]=(*f,uphyp(*f),er)
        return weights[v]
    row=[(0,0,0)]*(D+1)
    for s in range(L,0,-1):
        left=(U,0,0)
        for d in range(1,D+1):
            old=row[d]
            x=old[0]+left[0]; y=old[1]+left[1]; err=old[2]+left[2]
            fr,fi,fm,fe=weight(s*d)
            nx=(fr*x-fi*y)//U
            ny=(fi*x+fr*y)//U
            ne=2+ceildiv(fm*err+fe*(uphyp(x,y)+err),U)
            left=row[d]=(nx,ny,ne)
    # Each of the two truncation errors costs at most one tick.
    x=U+sum(p[0] for p in row[1:]); y=sum(p[1] for p in row[1:])
    err=2+sum(p[2] for p in row[1:])
    margins=[x,y,-x,-y]
    return max(range(4),key=margins.__getitem__) if max(margins)>err else None

def run(side):
    K=uphyp(side,side)
    L,D=tail_box(K)
    h=side*U
    points=[(0,0),(h,0),(h,h),(0,h),(0,0)]
    rows=[]
    depths=Counter()
    def cover(z,w,depth):
        direction=bound_segment(z,w,L,D)
        if direction is not None:
            rows.append(direction); depths[depth]+=1; return
        assert depth<25,(z,w,depth)
        mid=((z[0]+w[0])//2,(z[1]+w[1])//2)
        cover(z,mid,depth+1); cover(mid,w,depth+1)
    for z,w in zip(points,points[1:]):
        cover(z,w,0)
    rotations=[(b-a+2)%4-2 for a,b in zip(rows,rows[1:]+rows[:1])]
    assert -2 not in rotations
    assert sum(rotations)%4==0
    print(dict(side=side,abs_radius_upper=K,stage_cutoff=L,degree_cutoff=D,
               certified_segments=len(rows),by_depth=dict(sorted(depths.items())),
               winding=sum(rotations)//4),flush=True)

if __name__=='__main__':
    run(int(sys.argv[1]))

