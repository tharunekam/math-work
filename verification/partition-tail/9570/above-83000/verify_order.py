"""Verify PARI-format prime certificates using integer arithmetic and the bound #E(F_p) ≤ 2p+1."""
import argparse
import hashlib
import json
import math
from pathlib import Path
import subprocess
import time


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def scalar_leaf(prime):
    """Generate recursive Lucas data. Only this optional discovery step uses GNU factor."""
    table = {}
    def visit(p):
        if p == 2 or p in table:
            return
        raw = subprocess.check_output(["factor", str(p - 1)], text=True)
        factors = sorted(map(int, raw.split(":", 1)[1].split()))
        for q in set(factors):
            visit(q)
        for a in range(2, min(p, 10000)):
            if pow(a, p-1, p) == 1 and all(pow(a, (p-1)//q, p) != 1 for q in set(factors)):
                table[p] = [a, factors]
                return
        raise ValueError("No Lucas generator for terminal factor")
    visit(prime)
    return [[p, *table[p]] for p in sorted(table)]


def check_leaf(prime, rows):
    known = {2}
    for p, a, factors in rows:
        require(p > 2 and p not in known and all(q in known for q in factors), "Lucas dependencies")
        require(math.prod(factors) == p-1 and pow(a, p-1, p) == 1, "Lucas order multiple")
        require(all(pow(a, (p-1)//q, p) != 1 for q in set(factors)), "Lucas exact order")
        known.add(p)
    require(prime in known, "Terminal prime missing")


class Curve:
    """Jacobian doubling and mixed addition. All nonzero denominators must be units."""
    def __init__(self, n, a):
        self.n, self.a, self.units = n, a % n, 1

    def double(self, P):
        if P is None:
            return None
        X, Y, Z = P
        if Y == 0:
            return None
        n = self.n
        self.units = self.units * (2*Y) % n
        yy, zz = Y*Y % n, Z*Z % n
        S = 4*X*yy % n
        M = (3*X*X + self.a*(zz*zz % n)) % n
        x = (M*M-2*S) % n
        return x, (M*(S-x)-8*yy*yy) % n, (2*Y*Z) % n

    def add_affine(self, P, point):
        x, y = point
        if P is None:
            return x, y, 1
        n = self.n
        X, Y, Z = P
        zz = Z*Z % n
        H = (x*zz-X) % n
        sy = (y*zz % n)*Z % n
        R = (sy-Y) % n
        if H == 0:
            if R == 0:
                return self.double(P)
            require((sy+Y) % n == 0, "Mixed ordinate signs")
            return None
        self.units = self.units*H % n
        h2 = H*H % n
        h3 = H*h2 % n
        v = X*h2 % n
        x3 = (R*R-h3-2*v) % n
        return x3, (R*(v-x3)-Y*h3) % n, Z*H % n

    def mul(self, m, point):
        acc = None
        for bit in bin(m)[2:]:
            acc = self.double(acc)
            if bit == "1":
                acc = self.add_affine(acc, point)
        return acc

    def affine(self, P):
        require(P is not None, "Point reduced to infinity before the prime-order step")
        X, Y, Z = P
        inv = pow(Z, -1, self.n)
        return X*pow(inv,2,self.n)%self.n, Y*pow(inv,3,self.n)%self.n


def verify_curve_row(row, q):
    n,t,s,a,(x,y) = row
    require(n > 3 and math.gcd(n,6) == 1 and s > 0 and q > 1, "Invalid parameters")
    require(n+1-t == s*q, "Order linkage")
    # If n is composite its smallest prime divisor p satisfies p ≤ sqrt(n).
    require((q-1)**2 > 4*n, "Elementary group-size bound does not suffice")
    a,x,y = a%n,x%n,y%n
    b = (y*y-x*x*x-a*x) % n
    require(math.gcd((4*pow(a,3,n)+27*b*b)%n,n)==1, "Singular at a prime divisor")
    curve = Curve(n,a)
    Q = curve.affine(curve.mul(s,(x,y)))
    require((Q[1]**2-Q[0]**3-a*Q[0]-b)%n == 0, "Point left the curve")
    require(curve.mul(q,Q) is None, "q times the nonzero point is not infinity")
    require(math.gcd(curve.units,n)==1, "A division was invalid at some prime divisor")


def composite_witness(m):
    for base in (2,3,5,7,11,13,17,19,23,29,31,37):
        g=math.gcd(base,m)
        if 1<g<m:
            return ["factor",g]
        if g==1 and pow(base,m-1,m)!=1:
            return ["fermat",base]
    # A prime passes the strong test at every coprime base.
    d=m-1
    while d%2==0: d//=2
    for a in range(2,1000):
        g=math.gcd(a,m)
        if 1<g<m: return ["factor",g]
        x=pow(a,d,m)
        if x in (1,m-1): continue
        for _ in range(((m-1)//d).bit_length()-2):
            x=x*x%m
            if x==m-1: break
        else: return ["strong",a]
    raise ValueError("No compositeness witness found")


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("certificate",type=Path)
    ap.add_argument("receipt",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--leaf",type=Path,required=True)
    args=ap.parse_args()
    start=time.monotonic()
    chain=json.loads(args.certificate.read_bytes())
    original=json.loads(args.receipt.read_bytes())
    w=original["row"]
    # The wrapper accepts both the named PARI receipt and an explicit naming of its values.
    if not isinstance(w,dict): raise ValueError("Expected named fields for the partition row")
    n,p,q,k=(int(w[z]) for z in ("n","p","q","k"))
    A=p*q*(p-q)
    require(1<=k<=n and chain[0][0]==k*A-1,"Root does not match the partition row")
    leaf_n,leaf_t,leaf_s,_,_=chain[-1]
    leaf=(leaf_n+1-leaf_t)//leaf_s
    if not args.leaf.exists():
        args.leaf.write_text(json.dumps(scalar_leaf(leaf),separators=(",",":"))+"\n")
    check_leaf(leaf,json.loads(args.leaf.read_bytes()))
    known=leaf
    for row in reversed(chain):
        verify_curve_row(row,known)
        known=row[0]
    require(known==k*A-1,"Wrong final prime")
    earlier=[composite_witness(i*A-1) for i in range(1,k)]
    result={"n":n,"least_k":k,"prime_digits":len(str(known)),"certificate_sha256":digest(args.certificate),
        "curve_rows":len(chain),"smallest_floor_q_over_sqrt_N":min(((N+1-t)//s)//math.isqrt(N) for N,t,s,a,P in chain),
        "terminal_prime":leaf,"terminal_lucas_sha256":digest(args.leaf),"earlier_compositeness_witnesses":earlier,
        "method":"Short Weierstrass group law modulo each prime divisor, batch unit checks, elementary bound 2p+1, recursive Lucas terminal",
        "source_sha256":digest(Path(__file__)),"elapsed_seconds":round(time.monotonic()-start,3)}
    args.output.write_text(json.dumps(result,indent=2)+"\n")
    print(n,k,len(chain),result['elapsed_seconds'],flush=True)

if __name__=="__main__":
    main()
