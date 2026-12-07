"""Replay a uniform four-line construction without adding scalar-period factors."""
from hashlib import sha256
from itertools import combinations, product
from math import isqrt
from pathlib import Path
import json
import sys


def lin(direction, u, v, modulus):
    return (v if direction == -1 else u+direction*v)%modulus


def point(direction, value):
    return (0,value) if direction == -1 else (value,0)


def check_projection(a, b, power, order, direction, p):
    x,y = pow(a,power,p), pow(b,power,p)
    g = y if direction == -1 else x
    assert g != 1 and pow(g,order,p) == 1
    assert (x,y) == ((1,g) if direction == -1 else (g,pow(g,direction,p)))


def holes(data, direction, offsets, phases):
    q = data["prime"]
    return [(u,v) for u,v in product(range(q), repeat=2)
            if lin(direction,u,v,q) in offsets
            and all(lin(d,u,v,q) != c for (_,d),c in zip(data["pure"],phases,strict=True))]


def main():
    if hasattr(sys,"set_int_max_str_digits"):
        sys.set_int_max_str_digits(1_000_000)
    here = Path(__file__).resolve().parent
    read = lambda f: json.loads((here/f).read_text())
    z = read("stripe-720-four-lines.json")
    q = z["prime"]
    assert q == 29 and len(z["alphabet"]) == len(set(z["alphabet"])) == q
    base = read(z["baseline"])
    assert z["source"] == base["source"]
    k,l,B,C,D = z["source"]
    old_A,old_m = int(base["modulus"]),int(base["seed"])
    period = int(read("stripe-720-power-grids.json")["period"])
    seen = set()

    def parameters(p):
        assert p not in seen and old_A%p
        seen.add(p)
        assert p > 3 and all(p%v for v in range(2,isqrt(p)+1))
        assert pow(2,period,p) == pow(3,period,p) == 1
        return pow(2,B,p), pow(2,C,p)*pow(3,D,p)%p

    for p,d in z["pure"]:
        a,b = parameters(p)
        check_projection(a,b,1,q,d,p)
    assert len(z["pure"]) == 26 and len(z["packets"]) == 16
    for pack in z["packets"]:
        h = pack["h"]
        assert h in {2,3,5,7,11,13,17,19}
        for p,dq,dh,c in pack["rows"]:
            a,b = parameters(p)
            check_projection(a,b,h,q,dq,p)
            check_projection(a,b,q,h,dh,p)
            assert 0 <= c < h
        for u,v in product(range(h),repeat=2):
            assert any(lin(d,u,v,h) == c for p,dq,d,c in pack["rows"])
    assert len(seen) == 241

    representatives = z["representatives"]
    all_sets = set(combinations(range(q),4))
    classes = set()
    for R in representatives:
        assert len(set(R)) == 4 and tuple(R) in all_sets
        orbit = {tuple(sorted((a*t+b)%q for t in R)) for a in range(1,q) for b in range(q)}
        assert classes.isdisjoint(orbit)
        classes.update(orbit)
    assert len(representatives) == 33 and classes == all_sets
    worst = 0
    assert len(z["phase_strings"]) == q+1
    for direction,table in zip(range(-1,q), z["phase_strings"], strict=True):
        for R, encoded in zip(representatives,table,strict=True):
            phases = [z["alphabet"].index(c) for c in encoded]
            assert len(phases) == len(z["pure"])
            worst = max(worst, len(holes(z, direction, R, phases)))
    assert worst == len(z["packets"]) == 16

    example = z["example"]
    direction = example["direction"]
    offsets = set(example["offsets"])
    i,a,t = next((i,a,t) for i,R in enumerate(representatives)
                 for a in range(1,q) for t in range(q)
                 if {(a*x+t)%q for x in R} == offsets)
    sx,sy = point(direction,t)
    encoded = z["phase_strings"][direction+1][i]
    phases = [(a*z["alphabet"].index(w)+lin(d,sx,sy,q))%q
              for w,(_,d) in zip(encoded,z["pure"],strict=True)]
    gaps = holes(z, direction, offsets, phases)
    assigned = [(p,*point(d,c)) for (p,d),c in zip(z["pure"],phases,strict=True)]
    for i,(u,v) in enumerate(gaps):
        pack = z["packets"][i]
        h = pack["h"]
        def crt(x,y):
            return x + q*((y-x)*pow(q,-1,h)%h)
        for p,dq,dh,c in pack["rows"]:
            x,y = point(dh,c)
            assigned.append((p,crt(u,x),crt(v,y)))
    A,m = old_A,old_m
    for p,u,v in assigned:
        x,y = k+B*u+C*v,l+D*v
        r = -pow(pow(2,x,p)*pow(3,y,p)%p,-1,p)%p
        m += A*((r-m)*pow(A,-1,p)%p)
        A *= p
        assert 0 <= m < A and m%p == r
    receipt = example["expected"]
    assert [list(x) for x in gaps] == receipt["gaps"]
    assert len(assigned) == receipt["used"] == 241
    assert m%old_A == old_m and m > max(seen)
    for n,key,dk in [(m,"seedSha","source_digits"),(A,"modulusSha","modulus_digits")]:
        s = str(n)
        assert len(s) == receipt[dk] and sha256(s.encode()).hexdigest() == receipt[key]
    prior = read("stripe-720-two-prime-obstruction.json")["cases"][3]
    assert prior["anchor"] == [1131,720]
    killed = sum(lin(direction,int(u),int(v),q) in offsets for u,v in prior["witnesses"])
    assert killed == 4
    print("990 orbit-direction certificates cover any four prescribed parallel lines modulo 29.")
    print("All 241 prime factors preserve the old scalar period; 16 disjoint packets checked.")
    print("Example closes four prior witnesses. Decimal multiplier and modulus digits:",len(str(m)),len(str(A)))
    print("Multiplier SHA256:",receipt["seedSha"])


if __name__ == "__main__":
    main()
