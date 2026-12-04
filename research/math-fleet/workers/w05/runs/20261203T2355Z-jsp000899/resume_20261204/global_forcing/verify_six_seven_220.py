"""Exact exclusion of the single (6,7) word 2202201101110."""
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import sys
import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'matching_rigidity'))
from thirteen_multi_geometry import angular_coordinates, chord
from thirteen_tree_projection import V, trigpoly

J, K = (0,1,2,3), (0,3)
WORD = '2202201101110'
RANKS = ('223345566788223445568888133445778888223345566788223445567788132435467788'
         '112234455677112334455677122334455677112234456677112234556688112344557788123344567788')
x,y,_ = V
C = sp.factor


def rank(i,j):
    a,b=chord(i,j)
    k=2*(6*a+b-1)
    return tuple(map(int,RANKS[k:k+2]))


@lru_cache(None)
def rational_cosine(p):
    dx,dy=(max(abs(k[i]) for k,c in p) for i in (0,1))
    return trigpoly(p).as_expr()/((1+x*x)**dx*(1+y*y)**dy)


def main():
    assert len(RANKS)==156
    raw=angular_coordinates(J,K,tuple(map(int,WORD)))
    def old(i,j):
        return rational_cosine(tuple(sorted(raw[chord(i,j)].items())))
    assert rank(0,1)==rank(6,8)==(2,2)
    equality=sp.cancel(old(6,8)-old(0,1)).as_numer_denom()[0]
    expected=(x*x*y-2*x-y)*(3*x*x*y-2*x+y)
    assert not C(equality/expected).free_symbols
    assert equality != 0
    Y=2*x/(1+3*x*x)
    D={tuple(sorted((a,(a+b)%13))):C(rational_cosine(tuple(sorted(p.items()))).subs(y,Y))
       for (a,b),p in raw.items()}
    def dist(i,j):
        return sp.S.Zero if i==j else D[tuple(sorted((i,j)))]
    reps={1:dist(6,7),2:dist(0,1),3:dist(0,2),7:dist(0,7),8:dist(0,6)}
    for i,j,k in [(6,7,1),(0,1,2),(0,2,3),(0,7,7),(0,6,8)]:
        assert rank(i,j)==(k,k)

    for sites,wanted in [((0,1,6,12),(2,8,2,8,3,7)),((2,7,8,9),(8,8,7,1,2,1))]:
        pairs=list(combinations(sites,2))
        keep=[]
        for labels in product(*(range(rank(*e)[0],rank(*e)[1]+1) for e in pairs)):
            A,B,E,H,I,Jj=[reps[k] for k in labels]
            u,v,w=A+B-H,A+E-I,B+E-Jj
            det=C(8*A*B*E+2*u*v*w-2*A*w*w-2*B*v*v-2*E*u*u)
            if det==0:
                keep.append(labels)
                continue
            p=sp.Poly(sp.fraction(det)[0],x)
            while p.eval(0)==0:
                p=p.exquo(sp.Poly(x,x))
            assert p.count_roots(0,sp.Rational(1,5))==0
        assert keep==[wanted]
        for e,k in zip(pairs,wanted):
            if e in D: assert C(D[e]-reps[k])==0
            D[e]=reps[k]
        print('quartet',sites,'forced ranks',wanted)

    # Record each point i by the two scalar products of i-0 with 6-0 and 1-0.
    # Differences between these pairs pair in the inverse Gram matrix.
    pins=(6,1)
    G=sp.Matrix([[C((dist(0,i)+dist(0,j)-dist(i,j))/2) for j in pins] for i in pins])
    inv=G.inv().applyfunc(C)
    U={k:sp.Matrix([C((dist(0,k)+dist(0,v)-dist(v,k))/2) for v in pins])
       for k in (0,1,2,6,7,8)}
    def locate(k,a,b,c):
        L=sp.Matrix.vstack(*[(U[v]-U[a]).T*inv for v in (b,c)]).applyfunc(C)
        rhs=sp.Matrix([C((dist(0,v)-dist(0,a)+dist(k,a)-dist(k,v))/2) for v in (b,c)])
        return (L.inv()*rhs).applyfunc(C)
    diff=locate(9,2,7,8)-locate(12,0,1,6)
    discrepancy=C((diff.T*inv*diff)[0]-dist(9,12))
    expected=(-(3*x*x-1)**2*(27*x*x-1)*(9*x*x-12*x+1)*(9*x*x+12*x+1)
              /((x*x+1)*(9*x*x+1)**4))
    assert C(discrepancy-expected)==0
    root3=sp.sqrt(3)
    assert C(dist(0,2).subs(x,root3/9)-sp.Rational(9,7))==0
    root=(2-root3)/3
    assert rank(0,2)==(3,3) and rank(9,12)==(3,4)
    assert sp.simplify(dist(0,2).subs(x,root)-(4+root3)/13)==0
    assert sp.simplify(dist(9,12).subs(x,root)-(10-4*root3)/13)==0
    print('positive fibers in range',root3/9,root)
    print('both fibers violate diameter or rank order')


if __name__=='__main__':
    main()
