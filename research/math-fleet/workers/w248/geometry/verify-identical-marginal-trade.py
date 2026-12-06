"""A signed integral trade. All operations and reported neighborhood sizes are exact."""
from collections import Counter


def mul(a,b):
    p,q,r,s=a
    u,v,w,z=b
    return (p*u+q*w,p*v+q*z,r*u+s*w,r*v+s*z)


def inv(a):
    p,q,r,s=a
    return (s,-q,-r,p)


def neg(a):
    return tuple(-t for t in a)


def flip(a):
    p,q,r,s=a
    return (p,-q,-r,s)


def projective(a):
    return a if next(x for x in a if x)>0 else neg(a)


def from_columns(v,w):
    return (v[0],w[0],v[1],w[1])


def orbit(a):
    return {s for t in (a,inv(a),flip(a),inv(flip(a))) for s in (t,neg(t))}


def neighborhood(A,bilateral):
    S=(0,-1,1,0)
    T=(1,1,0,1)
    marks=(S,inv(S),T,inv(T))
    B=set(A)
    for a in A:
        for m in marks:
            B.add(mul(a,m))
            if bilateral:B.add(mul(m,a))
    return B


def seed(g):
    vertices=[(1,0),(0,1),(-1,0),(0,-1)]
    points=[(-1,1),(-1,-1),(1,-1),(1,1)]
    signs={}
    for i,w in enumerate(points):
        for j,s in ((i,1),((i+1)%4,-1)):
            a=projective(from_columns(vertices[j],w))
            assert a not in signs or signs[a]==s
            signs[a]=s
    assert len(signs)==4
    counts=Counter()
    for a,s in signs.items():
        for b,t in signs.items():
            for m in orbit(mul(mul(inv(a),g),b)):
                counts[m]+=s*t
    X={m for m,t in counts.items() if t>0}
    Y={m for m,t in counts.items() if t<0}
    assert len(X)==len(Y) and X.isdisjoint(Y)
    for A in (X,Y):
        assert all(a*d-b*c==1 for a,b,c,d in A)
        assert all(orbit(m)<=A for m in A)
    for i,j in ((0,2),(1,3),(0,1),(2,3)):
        assert Counter((v[i],v[j]) for v in X)==Counter((v[i],v[j]) for v in Y)
    return X,Y


def main():
    X,Y=seed((1,1,4,5))
    assert len(X)==len(Y)==64
    right=[neighborhood(A,False) for A in (X,Y)]
    bilateral=[neighborhood(A,True) for A in (X,Y)]
    assert [len(A)-64 for A in right]==[184,176]
    assert [len(A)-64 for A in bilateral]==[304,288]
    assert max(abs(t) for a in bilateral[0]|bilateral[1] for t in a)==20
    from math import gcd
    for n in range(17,41):
        A,B=seed((3,1,8,3)) if n==20 else (X,Y)
        def project(T):
            return {tuple(t%n for t in a) for a in T}
        a,b=project(A),project(B)
        assert len(a)==len(b)==len(A) and a.isdisjoint(b)
        for i,j in ((0,2),(1,3),(0,1),(2,3)):
            assert Counter((q[i],q[j]) for q in a)==Counter((q[i],q[j]) for q in b)
        first=[project(neighborhood(q,True)) for q in (a,b)]
        margin=[len(t)-2*len(a) for t in first]
        two=len(project(neighborhood(first[0]|first[1],True)))
        group=n*sum(gcd(gcd(i,j),n)==1 for i in range(n) for j in range(n))
        assert abs(margin[0]-margin[1])>=16 and group>2*two+max(margin)
    print('All finite crossing criteria checked at n=17,...,40.')
    print('Two disjoint symmetric 64-point integer sets; identical two row and two column marginals.')
    print('Right exterior 184/176. Bilateral exterior 304/288; maximum absolute entry 20.')


if __name__=='__main__':
    main()
