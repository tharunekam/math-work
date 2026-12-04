"""Replay all local Chabauty rows using division polynomials and integer residues."""
import ast
import sys
from functools import cache
from pathlib import Path

p = 449
mod = p*p
high = p**4
sqroots = {}
for y in range(p):
    sqroots.setdefault(y*y % p, []).append(y)

def inverse(x, modulus=mod):
    return pow(x, -1, modulus)

def normalized_log(a, b, c, xx, yy, order):
    """Return log([order]P)/(order*p) mod p. Assume y is a unit."""
    assert yy % p
    x = (xx+a*inverse(3)) % mod
    A = (b-a*a*inverse(3)) % mod
    B = (c-a*b*inverse(3)+2*a**3*inverse(27)) % mod
    y = yy % mod
    @cache
    def psi(n):
        if n < 5:
            return (0, 1, 2*y,
                    3*x**4+6*A*x*x+12*B*x-A*A,
                    4*y*(x**6+5*A*x**4+20*B*x**3-5*A*A*x*x
                         -4*A*B*x-8*B*B-A**3))[n] % mod
        k = n//2
        if n % 2:
            return (psi(k+2)*psi(k)**3-psi(k-1)*psi(k+1)**3) % mod
        return (psi(k)*inverse(2*y)
                *(psi(k+2)*psi(k-1)**2-psi(k-2)*psi(k+1)**2)) % mod
    n = order
    s = psi(n)
    assert s % p == 0
    phi = (x*s*s-psi(n-1)*psi(n+1)) % mod
    d = (psi(n+2)*psi(n-1)**2-psi(n-2)*psi(n+1)**2) % mod
    z = -4*y*phi*s*inverse(d) % mod
    return z//p*inverse(n,p) % p

def certify_record(raw):
    i, vals = raw
    root, eta, cap, a, b, c, x1, y1, x2, y2, x6, y6 = vals
    assert (root**6-6*root**4-6*root**3+54*root**2-12*root+14) % high == 0
    assert (321*eta+34*root**5+47*root**4-224*root**3
            +506*root**2+6784*root+2852) % high == 0
    def f(x): return x**3+a*x*x+b*x+c
    for x, y in [(x1,y1),(x2,y2),(x6,y6)]:
        assert (y*y-f(x)) % high == 0
    assert ((27*18-17*eta)*x1-17*cap) % high == 0
    assert ((162-eta)*x6-cap) % high == 0
    finite = {}
    for x in range(p):
        for y in sqroots.get(f(x)%p, []):
            finite[x,y] = None
    order = len(finite)+1
    assert order % p
    lp=normalized_log(a,b,c,x1,y1,order)
    lh=normalized_log(a,b,c,x2,y2,order)
    assert normalized_log(a,b,c,x6,y6,order) == (2*lh-lp)%p
    yield "EMBED", (i,root%p,order,lp,lh,eta%p,cap%p)
    yield "ROW", (i,eta%p,-1,-1,((eta%mod)//p)%p,0,0)
    for x,y in finite:
        xx=x
        if y:
            yy=(y+p*((f(xx)-y*y)//p)*inverse(2*y,p))%mod
            baseline=normalized_log(a,b,c,xx,yy,order)
        else:
            xx=(xx-p*(f(xx)//p)*inverse(3*xx*xx+2*a*xx+b,p))%mod
            yy=0
            baseline=0
        assert (f(xx)-yy*yy)%mod == 0
        if x:
            direction=(eta+cap*inverse(xx))%mod
            slope=(-2*yy*cap*inverse(xx)**2)%p
            r=direction%p
        else:
            direction=xx*inverse(eta*xx+cap)%mod
            slope=2*yy*cap*inverse(eta*xx+cap)**2%p
            r=p
        base=(direction//p-slope*baseline)%p
        yield "ROW",(i,r,x,y,base,slope*lp%p,slope*lh%p)

if __name__ == "__main__":
    lines=Path(sys.argv[1]).read_text().splitlines()
    target={(tag,tuple(ast.literal_eval(line[len(tag)+1:])))
            for line in lines for tag in ("EMBED","ROW") if line.startswith(tag+" ")}
    inputs=[ast.literal_eval(line[6:]) for line in lines if line.startswith("EXACT ")]
    assert [z[0] for z in inputs]==list(range(1,7))
    replay={row for raw in inputs for row in certify_record(raw)}
    assert replay==target, (len(replay),len(target),list(replay-target)[:3])
    print("Verified six embeddings and all", len(replay)-6, "residue points.")
