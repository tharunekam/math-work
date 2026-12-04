"""Determinants and Hermitian forms for the maximal direct (3,3) family."""
from itertools import combinations_with_replacement, product
from functools import lru_cache
from math import gcd,isqrt

ZERO=(0,0)
ONE=(1,0)
OMEGA=(0,1)
UNITS=((1,0),(-1,0),(0,1),(0,-1),(-1,-1),(1,1))
NONSQUARES=((-1,0),(0,-1),(1,1))
def plus(x,y): return x[0]+y[0],x[1]+y[1]
def minus(x,y): return x[0]-y[0],x[1]-y[1]
def mult(x,y):
    a,b=x;c,d=y
    return a*c-b*d,a*d+b*c-b*d
def conj(x): return x[0]-x[1],-x[1]
def norm(x): return x[0]**2-x[0]*x[1]+x[1]**2
def scale(n,x): return n*x[0],n*x[1]
def nonp(n,p):
    while n%p==0: n//=p
    return n
def prime_element(p):
    return next((a,b) for a in range(1,p) for b in range(1,p) if norm((a,b))==p)
def local_determinants(p):
    z=prime_element(p);w=conj(z)
    dif=[minus(z,mult(u,w)) for u in UNITS]
    dets=[mult(x,y) for x,y in combinations_with_replacement(dif,2)]
    dets.extend(minus(mult(z,z),mult(u,mult(w,w))) for u in NONSQUARES)
    return {m for x in dets for m in range(1,isqrt(norm(x))+1) if norm(x)%(m*m)==0}
@lru_cache(None)
def small(bound):
    cap=isqrt(2*bound)+1
    return tuple((a,b) for a in range(-cap,cap+1) for b in range(-cap,cap+1) if norm((a,b))<=bound)
def forms(m):
    for a in range(1,isqrt(3*m//2)+1):
        for b in small(a*a//3):
            if b!=min(mult(u,z) for u in UNITS for z in (b,conj(b))): continue
            d,r=divmod(m+norm(b),a)
            if not r and d>=a: yield a,b,d
def herm(h,x,y):
    a,b,d=h
    return plus(plus(mult(conj(x[0]),plus(scale(a,y[0]),mult(b,y[1]))),mult(conj(x[1]),mult(conj(b),y[0]))),scale(d,mult(conj(x[1]),y[1])))
def vectors(h,N):
    a,b,d=h;m=a*d-norm(b)
    for y in small(a*N//m):
        # Completing the square bounds |a*x+b*y|^2 <= a*N.
        # |a*x|^2 <= 2*a*N+2*N(b)*N(y).
        for x in small((2*a*N+2*norm(b)*norm(y))//(a*a)):
            if herm(h,(x,y),(x,y))==(N,0): yield x,y
def operators(h,anti=False):
    a,b,d=h;goal=conj(b) if anti else b
    for x,y in product(vectors(h,a),vectors(h,d)):
        if herm(h,x,y)!=goal: continue
        yield (x[0],y[0],x[1],y[1])
def apply(M,x):
    return plus(mult(M[0],x[0]),mult(M[1],x[1])),plus(mult(M[2],x[0]),mult(M[3],x[1]))
def adj(h):
    a,b,d=h
    return ((d,0),scale(-1,b),scale(-1,conj(b)),(a,0))
def mm(A,B):
    return (plus(mult(A[0],B[0]),mult(A[1],B[2])),plus(mult(A[0],B[1]),mult(A[1],B[3])),plus(mult(A[2],B[0]),mult(A[3],B[2])),plus(mult(A[2],B[1]),mult(A[3],B[3])))
def survives(h,m,ps):
    group=tuple(operators(h));adjugate=adj(h)
    for p in ps:
        q=nonp(m,p);z=prime_element(p);w=conj(z)
        for M in group:
            diff=tuple(minus(mult(z,v),w if i in (0,3) else ZERO) for i,v in enumerate(M))
            if all(a%q==b%q==0 for a,b in mm(diff,adjugate)): break
        else: return False
    return True
def disc_type(h):
    a,b,d=h;m=a*d-norm(b)
    # Integer Smith invariants of the order m^2 discriminant group.
    def block(z): a,b=z;return [[a,-b],[b,a-b]]
    import sympy as s
    from sympy.matrices.normalforms import smith_normal_form
    M=s.Matrix(s.BlockMatrix([[s.Matrix(block(z)) for z in row] for row in [((a,0),b),(conj(b),(d,0))]]))
    R=smith_normal_form(M,domain=s.ZZ)
    return tuple(abs(int(R[i,i])) for i in range(4))
def shortest_rational(h):
    a,b,d=h;largest=0
    for M in operators(h,anti=True):
        if mm(M,tuple(map(conj,M)))!=(ONE,ZERO,ZERO,ONE): continue
        for n in range(1,3*a+1):
            if any(apply(M,tuple(map(conj,v)))==v for v in vectors(h,n)):
                largest=max(largest,n);break
        else: raise RuntimeError((h,M))
    return largest
def run():
    ps=(7,13,19)
    allowed={p:local_determinants(p) for p in ps}
    for p in ps: print('local square-root determinants',p,sorted(allowed[p]))
    cap=max(allowed[7])*max(7**next(i for i in range(5) if n%7**(i+1)!=0) for n in allowed[13])
    poss=[m for m in range(1,cap+1) if all(nonp(m,p) in allowed[p] for p in ps)]
    print('max search bound',cap,'determinants',poss)
    best=0;total=0;nr=0
    for m in poss:
        ff=list(forms(m))
        keep=[f for f in ff if survives(f,m,(7,13,19,31,37,43,61,67,73,79,97,103))]
        types={disc_type(f) for f in keep}
        all_a=[(f,shortest_rational(f)) for f in ff if disc_type(f) in types]
        n=max((n for f,n in all_a),default=0);best=max(n,best);total+=len(keep);nr+=len(all_a)
        print('m',m,'reduced forms',len(ff),'F after actual kernels',len(keep),'A compatible',len(all_a),'worst rational minimum',n)
    print('total F',total,'A',nr,'global rational homomorphism norm bound',best)
if __name__=='__main__': run()
