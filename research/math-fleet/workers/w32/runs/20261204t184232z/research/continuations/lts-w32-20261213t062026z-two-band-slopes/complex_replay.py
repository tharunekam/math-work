"""Separate integer Horner replay of the complex two-band fans (research only)."""
from collections import Counter
from math import lcm
from itertools import product
import json


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def mul(a, b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def sub(a, b):
    return a[0]-b[0], a[1]-b[1]


def scale(a, k):
    return a[0]*k, a[1]*k


def norm(a):
    return a[0]**2+a[1]**2


G = (1, 0)
for p in ((22,23),(28,15),(10,3),(10,1),(3,2),(2,1)):
    G = mul(G, p)
GC = G[0], -G[1]
D = 7
powers = [(1, 0)]
for _ in range(D):
    powers.append(mul(powers[-1], GC))


def evaluate(coeff):
    r = (0, 0)
    for j in range(D, -1, -1):
        r = add(mul(r, G), mul(coeff[j], powers[D-j]))
    return r


def point(p, v):
    p = tuple(p)+((0,0),)*(3-len(p))
    v = tuple(v)+((0,0),)*(3-len(v))
    return p, v, evaluate(p+((0,0),(0,0))+v)


def equal_slope(a, b):
    return mul(a[1][0],b[0][0]) == mul(b[1][0],a[0][0])


def equal_class(a, b):
    return all(mul(x,b[0][0]) == mul(y,a[0][0]) for x,y in zip(a[0],b[0]))


def run(h, t, control, extra):
    den = lcm(*(k*k+1 for k in range(2,h+2)))
    w = [((k*k-1)*(den//(k*k+1)),2*k*(den//(k*k+1))) for k in range(2,h+2)]
    a, b = [], []
    for j in range(1,t+1):
        ca, cb = (100*j*den,0), ((100*j+40)*den,0)
        va, vb = scale(ca,2), scale(cb,-1)
        a.append(point([ca],[va]))
        b.append(point([cb],[vb]))
        for k, wk in enumerate(w):
            wl = w[(k+1)%h] if control else wk
            a.append(point([sub(cb,scale(wk,2))],[sub(vb,wl)]))
            b.append(point([sub(ca,wk)],[sub(va,scale(wl,3))]))
    if extra:
        for j in range(1,h//2+1):
            p = [((j+300)*den,den),(den,j*den),(den,0)]
            q = [((j+500)*den,-den),(den,-j*den),(0,den)]
            s, r = (j%5-2,j%3+1), (j%7+1,-(j%4)-1)
            a.append(point(p,[mul(x,s) for x in p]))
            b.append(point(q,[mul(x,r) for x in q]))
    n = len(a)
    assert n == len(b) and len({x[2] for x in a+b}) == 2*n
    all_labels = set()
    peak = peak_unequal = peak_nonproj = nonproj_edges = 0
    large = [0,0]
    for side, (pins, targets) in enumerate(((a,b),(b,a))):
        for pin in pins:
            f, u, e = Counter(), Counter(), Counter()
            for q in targets:
                L = norm(sub(pin[2],q[2]))
                assert L > 0
                f[L] += 1
                if side == 0:
                    all_labels.add(L)
                if not equal_slope(pin,q):
                    u[L] += 1
                    if not equal_class(pin,q):
                        e[L] += 1
                        nonproj_edges += 1
            peak = max(peak,max(f.values(),default=0))
            z = max(u.values(),default=0)
            peak_unequal = max(peak_unequal,z)
            peak_nonproj = max(peak_nonproj,max(e.values(),default=0))
            large[side] += z >= h
    assert peak_nonproj <= 4
    return dict(h=h,t=t,control=control,extra=extra,n=n,edges=n*n,
                palette=len(all_labels),max_pinned=peak,max_unequal_slope=peak_unequal,
                max_unequal_and_nonprojective=peak_nonproj,
                large_unequal_pins_A=large[0],large_unequal_pins_B=large[1],
                directed_nonprojective_edges=nonproj_edges)


if __name__ == '__main__':
    rows = [run(*args) for args in product((4,8,16,32,64),(1,2),(False,True),(False,True))]
    print(json.dumps(dict(classification='RESEARCH_ONLY',rows=rows,
                          total_edges=sum(r['edges'] for r in rows)),indent=2))
