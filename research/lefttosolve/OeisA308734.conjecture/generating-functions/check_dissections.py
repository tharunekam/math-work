"""Verify exact coefficients through a finite cutoff by integer convolution."""
import argparse
from math import isqrt


def monomials(indices, size):
    out = [0] * size
    for i in indices:
        if 0 <= i < size:
            out[i] += 1
    return out


def add(*args):
    return [sum(xs) for xs in zip(*args)]


def conv(x, y):
    n = len(x)
    xs = [(i, a) for i, a in enumerate(x) if a]
    ys = [(j, b) for j, b in enumerate(y) if b]
    out = [0] * n
    for i, a in xs:
        for j, b in ys:
            if i + j >= n:
                break
            out[i+j] += a*b
    return out


def mul(*args):
    out = [1] + [0] * (len(args[0])-1)
    for a in args:
        out = conv(out, a)
    return out


def powers(base, bound):
    x = 1
    while x <= bound:
        yield x
        x *= base


def compose(x, e):
    return [x[i//e] if i % e == 0 else 0 for i in range(len(x))]


def shift(x, e):
    return ([0]*e+x)[:len(x)]


def scale(x, c):
    return [c*v for v in x]


def check(N):
    size = N+1
    z = monomials((x*x for x in range(isqrt(N)+1)), size)
    odd = monomials((x*x for x in range(1, isqrt(N)+1, 2)), size)
    P = {}
    H = {}
    for g in (9, 25):
        P[g] = monomials((u*v for u in powers(4,N) for v in powers(g,N//u)),size)
        hg = H[g] = mul(P[g],z)
        overlap = compose(P[g],4*g)
        assert add(P[g],overlap)==add(compose(P[g],4),compose(P[g],g),monomials([1],size))
        assert all(hg[4*k]==hg[k] for k in range(size//4))
    assert all(H[9][9*k]==H[9][k] for k in range(size//9))
    assert all(H[9][n]==0 for n in range(3,size,3) if n%9)
    assert all(H[25][n]==0 for n in range(0,size,3))
    Z=mul(z,z)
    D=monomials(powers(4,N),size)
    C=mul(D,Z)
    G3=mul(P[9],Z)
    primitive3=add(Z,scale(compose(Z,9),-1))
    assert min(primitive3)>=0 and not any(primitive3[::3])
    assert G3==add(compose(G3,9),C,mul(compose(P[9],9),primitive3))
    assert all(G3[m]==C[m]+(G3[m//9] if m%9==0 else 0) for m in range(0,size,3))
    F=mul(H[9],H[25])
    assert F[:2]==[0,0] and F[2]==1
    A=monomials(powers(9,N),size)
    B=monomials(powers(25,N),size)
    allodd=mul(A,B,odd,odd)
    assert all(F[4*k]==F[k]+allodd[4*k] for k in range(size//4))
    terms=add(scale(mul(A,B,odd,compose(odd,4)),2),mul(compose(A,4),B,odd,odd),
              mul(A,compose(B,4),odd,odd))
    assert all((F[n] if n%8==7 else 0)==terms[n] for n in range(size))
    smallsize=(N-7)//8+1
    def geom(g):
        return monomials(((t-1)//8 for t in powers(g,8*smallsize)),smallsize)
    a,b=geom(9),geom(25)
    psi=monomials((j*(j+1)//2 for j in range(isqrt(2*smallsize)+2)),smallsize)
    phi=add(z[:smallsize],z[:smallsize]);phi[0]=1
    assert mul(psi,psi)==mul(phi,compose(psi,2))
    extracted=add(scale(mul(a,b,psi,compose(psi,4)),2),
                  mul(compose(a,4),b,psi,psi),mul(a,compose(b,4),psi,psi))
    assert extracted==F[7::8]
    g=mul(psi,psi);h=mul(psi,compose(psi,4))
    def divisor_sum(m):
        def chi(d): return (0,1,0,-1)[d%4]
        return sum(chi(d)+(chi(m//d) if d*d!=m else 0)
                   for d in range(1,isqrt(m)+1) if m%d==0)
    assert all(g[k]==divisor_sum(4*k+1) and 2*h[k]==divisor_sum(8*k+5)
               for k in range(smallsize))
    assert all(g[9*k+2]==g[k] for k in range((smallsize-3)//9+1))
    assert all(h[9*k+5]==h[k] for k in range((smallsize-6)//9+1))
    for v,add5 in ((g,6),(h,15)):
        assert all(v[25*k+add5]>=v[k] for k in range((smallsize-1-add5)//25+1))
    for d in (9,25):
        failed={}
        for r in range(d):
            fail=next((k for k in range((smallsize-1-r)//d+1)
                       if extracted[d*k+r]<extracted[k]),None)
            if fail is not None:failed[r]=[fail,extracted[fail],extracted[d*fail+r]]
        print(f'failed coefficientwise dilations modulus={d}: {len(failed)}/{d}; '
              f'input-k,source,target by digit={failed}')
    print(f"checked exact coefficients from n=0 through {N}")
    print(f"three 7-mod-8 branches checked through k={smallsize-1}")
    print("Mahler, binary 4- and 9-descent, mod-3 support, four-coordinate 4-descent, "
          "and Gauss duplication all passed")


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("cutoff",type=int,nargs="?",default=4095)
    a=p.parse_args()
    check(a.cutoff)
