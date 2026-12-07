"""Check the first four affine pencils against every existing 720-stripe witness."""
from fractions import Fraction
from math import gcd, isqrt, prod
from pathlib import Path
import json
import sys

packets = [
    (41,35,23, [(83,16),(739,15),(2953,33),(165313,29)]),
    (43,15,5, [(173,3),(431,11),(1033,34),(1549,17),(4129,2)]),
    (47,14,24, [(283,38),(1129,36),(1693,43),(3761,28),(4513,24),(5641,14),(13537,7)]),
    (53,25,15, [(107,16),(6361,33),(6679,52),(10177,23),(12721,10),(30529,26)]),
]
L = 1145061267962677534909440000
here = Path(__file__).resolve().parent
if hasattr(sys,"set_int_max_str_digits"):
    sys.set_int_max_str_digits(100000)
read = lambda name: json.loads((here/name).read_text())
old = read("stripe-720-first-fresh.json")
m,A = int(old["seed"]),int(old["modulus"])
original_m,original_A = m,A
points = []
for cell in read("stripe-720-tree-density.json")["cases"]:
    k,l = map(int,cell["witness"][2:])
    if cell["anchor"] == [1131,720]:
        k += 2*(L//121)
        l += 2*720*(L//121)
    assert [k%4320,l%4320] == cell["anchor"]
    assert k%288==267 and l%720==0
    assert gcd(1+pow(2,k,A)*pow(3,l,A)*m,A)==1
    points.append((k,l,(k-267)//288,l//720))
covered = set()
remaining = Fraction(1)
for q,s,v,rows in packets:
    assert L%q and all(q%h for h in range(2,isqrt(q)+1))
    assert len({d for p,d in rows})==len(rows)
    remaining *= Fraction(q*q-1-len(rows)*(q-1),q*q)
    for p,d in rows:
        assert gcd(p,A)==1 and all(p%h for h in range(2,isqrt(p)+1))
        a=pow(2,288,p)
        assert a!=1 and pow(a,q,p)==1 and pow(a,d,p)==pow(3,720,p)
        coeff=pow(2,267+288*s,p)*pow(3,720*v,p)%p
        m += A*((-pow(coeff,-1,p)-m)*pow(A,-1,p)%p)
        A *= p
        for i,(k,l,u,t) in enumerate(points):
            if (u-s+d*(t-v))%q==0:
                assert (1+m*pow(2,k,p)*pow(3,l,p))%p==0
                covered.add(i)
assert len(points)==len(covered)==25
assert m%original_A==original_m and A==original_A*prod(p for *_,rows in packets for p,d in rows)
print("22 compatible prime factors protect all 25 former witnesses")
print("Exact fraction of each former uncovered cell added:",1-remaining)
