"""Construct stdin for the rational sum and origin search from Cremona intpts."""
import argparse
import hashlib
import json
from collections import defaultdict
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path


def integers(token):
    return [int(v) for v in token.strip("[]").split(",") if v]


def monic(coeff):
    a1, a2, a3, a4, a6 = coeff
    return 4*a2+a1*a1, 16*a4+8*a1*a3, 64*a6+16*a3*a3


def cubic_roots(A, B, C):
    """Bound integral roots and bisect the monotone intervals between critical points."""
    f = lambda x: ((x+A)*x+B)*x+C
    bound = 2+max(abs(A), abs(B), abs(C))
    cuts = {-bound, bound}
    delta = A*A-3*B
    if delta > 0:
        h = isqrt(delta)
        for approx in [(-A-h)//3, (-A+h)//3]:
            cuts.update(j for j in range(approx-2, approx+3) if abs(j)<bound)
    cuts = sorted(cuts)
    roots = {z for z in cuts if not f(z)}
    for l, r in zip(cuts, cuts[1:]):
        fl, fr = f(l), f(r)
        if fl*fr >= 0:
            continue
        while r-l > 1:
            m = (l+r)//2
            fm = f(m)
            if not fm:
                roots.add(m)
                break
            if fm*fl>0:
                l=m
            else:
                r=m
    return sorted(roots)


def normalize(roots, points):
    r = min(roots)
    g = gcd(*(e-r for e in roots))
    h, p = 1, 2
    while p*p<=g:
        while g%(p*p)==0:
            h*=p
            g//=p*p
        if g%p==0:
            g//=p
        p+=1
    roots=tuple(sorted((e-r)//h**2 for e in roots))
    return roots, {(Fraction(x-r,h*h),Fraction(abs(y),h**3)) for x,y in points if y}


def rows(directory, manifest):
    for name, blob, counts in manifest:
        data=(directory/name).read_bytes()
        assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==blob
        for line in data.decode().splitlines():
            label, coeff, xs=line.split()
            yield label, coeff, xs


def point(A,B,C,x):
    X=4*x
    value=((X+A)*X+B)*X+C
    Y=isqrt(value)
    assert Y*Y==value
    return X,Y


def transfer(directory, manifest):
    groups=defaultdict(set)
    classes=set()
    transfers=0
    for label, coeff, xs in rows(directory,manifest):
        if xs.count(",")+1<8:
            continue
        A,B,C=monic(integers(coeff))
        roots=cubic_roots(A,B,C)
        if len(roots)!=1:
            continue
        e,=roots
        H=3*e*e+2*A*e+B
        if H<=0 or isqrt(H)**2!=H:
            continue
        L=3*e+A
        roots=(0,L-2*isqrt(H),L+2*isqrt(H))
        pts=[]
        for x in integers(xs):
            X,Y=point(A,B,C,x)
            z=X-e
            if not z or not Y:
                continue
            v=z+L+Fraction(H,z)
            w=Y*(1-Fraction(H,z*z))
            assert w*w==(v-roots[0])*(v-roots[1])*(v-roots[2])
            pts.append((v,w))
        roots,pts=normalize(roots,pts)
        groups[roots].update(pts)
        classes.add(label.rstrip("0123456789"))
        transfers+=1
    assert transfers==4481 and len(groups)==3622
    for label, coeff, xs in rows(directory,manifest):
        if label.rstrip("0123456789") not in classes:
            continue
        A,B,C=monic(integers(coeff))
        roots=cubic_roots(A,B,C)
        if len(roots)!=3:
            continue
        roots,pts=normalize(roots,[point(A,B,C,x) for x in integers(xs)])
        if roots in groups:
            groups[roots].update(pts)
    assert sum(map(len,groups.values()))==55052
    return groups


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("intpts",type=Path)
    ap.add_argument("--manifest",type=Path,default=Path(__file__).with_name("sources.json"))
    args=ap.parse_args()
    for roots,pts in sorted(transfer(args.intpts,json.loads(args.manifest.read_text())).items()):
        row=[*roots,len(pts),0,0,3]
        for x,y in sorted(pts):
            row.extend((x,y))
        for e in roots:
            row.extend((e,0,0))
        print(*row)
