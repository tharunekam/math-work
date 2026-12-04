"""Tabulate intersections of old root-of-unity orbits for the twelve quadratic traces."""
from itertools import product
from joint_traces import *
from axis_saturation import direct_points
from quad_trace import add

def finite(p,u):
    data=seed(p,u)
    if data is None:return
    axes=direct_points(p,u)
    gs=[(axes[2][0]**3-axes[i][0]**3)%p for i in (0,1)]
    mu=next(i for i in range(2,p) if i**3%p==1)
    old={}
    for row in (0,1,2):
        ranges=product(range(3),repeat=2 if row==2 else 3)
        for v in ranges:
            e=(*v,0) if row==2 else v
            h,j,k=[pow(mu,e[i],p)*(1 if row==2 else axes[i][row])%p for i in range(3)]
            def get(x,gap):
                if x==k:return None
                return 12*gap*(row!=2)*pow(k-x,-1,p)%p,36*gap*(k+x)*pow(k-x,-1,p)%p
            d=get(h,gs[0]),get(j,gs[1])
            assert d not in old
            old[d]=(row,*e)
    return axes,old

def inv(P,p):return None if P is None else (P[0],-P[1]%p)

def summarize(p,u,show=False):
    A,old=finite(p,u);R0=[list(map(int,x.split())) for x in (Path(__file__).with_name('joint_survivors.tsv')).read_text().splitlines()[1:]]
    for a,b,c,d in R0:
        def point(i,m,n):
            L=direct(A[i][0],A[2][0],p);U=direct(A[i][1],A[2][1],p)
            return add(affine(mul(L,m,p),p),affine(mul(U,n,p),p),p)
        T=point(0,a,b),point(1,c,d)
        pairs={}
        for x,n in old.items():
            partner=tuple(add(t,inv(r,p),p) for r,t in zip(x,T))
            if partner in old:pairs[n]=old[partner]
        # The Gauss ratio h/j determines the tangent direction on the image via (j/h)^2.
        def gauss(z):
            row,i,j,k=z;w=next(i for i in range(2,p) if i**3%p==1)
            v=pow(w,(j-i)%3,p)
            if row!=2:v=v*A[1][row]*pow(A[0][row],-1,p)%p
            return v*v%p
        tans=[z for z,q in pairs.items() if gauss(z)==gauss(q)]
        print((a,b,c,d),'known',len(pairs),'tangent',len(tans),'initial multiplicity',len(pairs)+len(tans),'unexpected non-2-cycles',sum(pairs.get(y)!=x for x,y in pairs.items()))
        if show:print('pairs',sorted(pairs.items()),'tangents',tans)

if __name__=='__main__':summarize(103,2 if finite(103,2) else next(i for i in range(2,103) if finite(103,i)))
