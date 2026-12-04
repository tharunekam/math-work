"""Whole-plane clique upper bounds for the sharp dodecagon pair's twelve distances.
Coefficients (a,b) represent the exact real number a+b*sqrt(3).
"""
import json
import time
from itertools import combinations

Z=(0,0)
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def sub(x,y): return (x[0]-y[0],x[1]-y[1])
def mul(x,y): return (x[0]*y[0]+3*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def scale(c,x): return (c*x[0],c*x[1])
def sq(x): return mul(x,x)
def sign(x):
    a,b=x
    if a==0: return (b>0)-(b<0)
    if b==0: return (a>0)-(a<0)
    if (a>0)==(b>0): return (a>0)-(a<0)
    t=a*a-3*b*b
    return ((t>0)-(t<0))*((a>0)-(a<0))
def palette():
    A={(2,-1),(1,0),(2,0),(3,0),(2,1),(4,0)}
    s=(2,-1)
    B={mul(s,a) for a in A}
    # Coordinates of inner vertex (1/2,(2-sqrt(3))/2) versus each outer vertex.
    # Twice the outer coordinates lie in Z[sqrt(3)].
    cos2=[(2,0),(0,1),(1,0),Z,(-1,0),(0,-1),(-2,0),(0,-1),(-1,0),Z,(1,0),(0,1)]
    sin2=cos2[9:]+cos2[:9]
    C=set()
    for c,t in zip(cos2,sin2):
        v=add(c,mul(s,t))
        assert all(k%2==0 for k in v)
        C.add(sub(add((1,0),s),(v[0]//2,v[1]//2)))
    assert len(A|B|C)==12
    return sorted(A|B|C)

def graph(d,D):
    # All coordinates multiplied by 2*sqrt(d); anchors are (0,0) and (2d,0).
    # A point not collinear with the anchors has y != 0.
    P=[]
    for a in D:
        for b in D:
            x=sub(add(d,a),b)
            u=sub(scale(4,mul(d,a)),sq(x))
            if sign(u)>0:
                for e in (-1,1):
                    P.append((x,u,e))
    G=[0]*len(P)
    E={}
    col=[0]*len(P)
    ds=[scale(4,mul(d,t)) for t in D]
    for i,(x,u,s) in enumerate(P):
        for j in range(i):
            y,v,e=P[j]
            base=add(sq(sub(x,y)),add(u,v))
            prod4=scale(4,mul(u,v))
            for w in ds:
                diff=sub(base,w)
                if sign(diff)==s*e and sq(diff)==prod4:
                    # Exact 2*y_i*y_j in actual signed, scaled coordinates.
                    E[j,i]=diff
                    break
            else:
                continue
            # Only admit pairs not collinear with either anchor.
            # Determinant with anchor a is zero iff (x-a)*y_j=(y-a)*y_i.
            def anchor_collinear(ax):
                X=sub(x,ax); Y=sub(y,ax)
                return (sign(X)*e==sign(Y)*s and mul(sq(X),v)==mul(sq(Y),u))
            if anchor_collinear(Z) or anchor_collinear(scale(2,d)):
                continue
            G[i]|=1<<j
            G[j]|=1<<i
    return P,G,E

def clique(P,G,E):
    # Greedy coloring each node bounds clique size for the current suffix.
    best=[]
    nodes=0
    def twice_product(i,j):
        if i==j: return scale(2,P[i][1])
        return E[min(i,j),max(i,j)]
    def recurse(T,mask):
        nonlocal best,nodes
        nodes+=1
        if len(T)>len(best): best=T[:]
        if not mask or len(T)+mask.bit_count()<=len(best): return
        ordered=[]; colors=[]; remaining=mask; color=0
        while remaining:
            color+=1; able=remaining
            while able:
                bit=able&-able; i=bit.bit_length()-1
                ordered.append(i);colors.append(color)
                remaining^=bit
                able &= ~bit & ~G[i]
        for i,c in zip(reversed(ordered),reversed(colors)):
            if len(T)+c<=len(best):return
            candidate=mask&G[i]
            if T:
                # For each j in T, discard h if determinant of triple i,j,h
                # vanishes, multiplying it by the nonzero 2*y_i.
                Xi=P[i][0]
                for j in T:
                    Xj=sub(P[j][0],Xi)
                    Yj=sub(twice_product(i,j),scale(2,P[i][1]))
                    scan=candidate
                    while scan:
                        u=scan&-scan; h=u.bit_length()-1; scan^=u
                        Xh=sub(P[h][0],Xi)
                        Yh=sub(twice_product(i,h),scale(2,P[i][1]))
                        if mul(Xj,Yh)==mul(Xh,Yj):
                            candidate^=u
            recurse(T+[i],candidate)
            mask^=1<<i
    recurse([], (1<<len(P))-1)
    return best,nodes

if __name__=='__main__':
    D=palette()
    print(json.dumps({'distance_palette':D}),flush=True)
    for d in D:
        start=time.monotonic()
        P,G,E=graph(d,D)
        B,nodes=clique(P,G,E)
        print(json.dumps({'anchor':d,'points':len(P),'edges':sum(x.bit_count() for x in G)//2,'nodes':nodes,
            'max_noncollinear':len(B)+2,'witness_points':[P[i] for i in B],
            'seconds':round(time.monotonic()-start,3)}),flush=True)
