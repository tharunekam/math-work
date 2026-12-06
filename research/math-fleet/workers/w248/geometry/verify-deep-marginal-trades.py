"""Independently check the constant/linear coefficients of both rational trade templates."""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from fractions import Fraction
spec=spec_from_file_location('trades',Path(__file__).with_name('verify-identical-marginal-trade.py'))
tr=module_from_spec(spec)
spec.loader.exec_module(tr)


def seed_matrix(k,generic):
    U=(1,0,k,1)
    if generic:
        A=(0,1,-1,-3)
        return tr.mul(tr.mul(A,U),A)
    return tr.mul(U,(1,1,0,1))


def raw(k,generic):
    vs=[(1,0),(0,1),(-1,0),(0,-1)]
    ws=[(-1,1),(-1,-1),(1,-1),(1,1)]
    Z={tr.projective(tr.from_columns(vs[j],w)) for i,w in enumerate(ws) for j in (i,(i+1)%4)}
    g=seed_matrix(k,generic)
    E=[]
    for a in sorted(Z):
        for b in sorted(Z):
            z=tr.mul(tr.mul(tr.inv(a),g),b)
            for m in (z,tr.inv(z),tr.flip(z),tr.inv(tr.flip(z))):
                for q in (m,tr.neg(m)):
                    E.append(q)
                    for h in ((1,1,0,1),(1,-1,0,1),(0,-1,1,0),(0,1,-1,0)):
                        E.extend([tr.mul(h,q),tr.mul(q,h)])
    return E


def main():
    for generic in (False,True):
        at_zero,at_one=raw(0,generic),raw(1,generic)
        C=max(abs(t) for m in at_zero for t in m)
        slopes=[tuple(q[i]-p[i] for i in range(4)) for p,q in zip(at_zero,at_one)]
        B=max(abs(t) for m in slopes for t in m)
        assert all(any(m) for m in slopes)
        assert 2*C<100 and 10000-C>B*101+C
        combined=[set(),set()]
        for whole in (100,10000):
            k=whole+Fraction(1,2)
            P,Q=tr.seed(seed_matrix(k,generic))
            assert len(P)==len(Q)==64
            for ix,T in enumerate((P,Q)):
                combined[ix].update(T)
                assert all(any(x.denominator==2 for x in m) for m in T)
                if generic:
                    assert all(0 not in m and len({abs(t) for t in m})==4 for m in T)
        ordinary=[len(tr.neighborhood(X,False))-len(X) for X in combined]
        bilateral=[len(tr.neighborhood(X,True))-len(X) for X in combined]
        assert all(len(X)==128 for X in combined) and combined[0].isdisjoint(combined[1])
        for X in combined:
            for m in X:
                assert any(tr.mul(m,s) not in X and tr.mul(s,m) not in X
                           for s in ((1,1,0,1),(1,-1,0,1)))
        if generic:
            assert bilateral==[752,768]
        else:
            assert ordinary==[368,352] and bilateral==[608,592]
        print(dict(generic=generic,constant_bound=C,slope_bound=B,
                   paired_ordinary_exteriors=ordinary,paired_bilateral_exteriors=bilateral))


if __name__=='__main__':
    main()
