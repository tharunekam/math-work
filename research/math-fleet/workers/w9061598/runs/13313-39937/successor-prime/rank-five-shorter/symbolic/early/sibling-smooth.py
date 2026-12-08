"""Check both assignments in which at least one fixed primary has a smooth successor."""
from pathlib import Path
import json
from math import gcd, prod

root = Path(__file__).resolve().parent
read = lambda name: json.loads((root / name).read_bytes())
profiles = read("pair-dyadic.json")
chars = [int(x) for x in read("../fixed/choices.json")["companion"]]
known = {int(q) for v in read("quadratic-lifts.json") for q in [v["discriminant"]]}
assert all(q in known for q in chars)
marks = [13313,39937,1238926361552897,93461639715357977769163558199606896584051237541638188580280321]
C = (2**3328+1)//((2**256+1)*13313*39937)
right, left = set(), set()
for row in profiles:
    arr = [1]
    for q in row["tips"]:
        arr += [d*int(q) for d in arr]
    for z in row["rows"]:
        if z["kind"] != "sibling":
            continue
        j,m = int(z["j"])-1, int(z["j2"])-1
        right.update(d for d in arr if d%64==1)
        for mult,sign in [(j,1),(m,1),(j*m,-1)]:
            left.update(sign*d for d in arr if (mult*d)%64==1)
right = sorted(d for d in right if all(d%q for q in chars))
for base in marks[:2]:
    N = (base**64+1)//2
    res=1
    for d in sorted(left):
        res = res*(N-2*d-1)%C
    assert gcd(C,N-1)==gcd(C,res)==1
    cap=(N//2**57+1)//2
    smooth=[1]
    for mark in marks:
        more=[]
        for d in smooth:
            x=d
            while x<=cap:
                more.append(x)
                x*=mark
        smooth=more
    tested=0
    for d in right:
        for u in smooth:
            h=d*u
            if 1<h<=cap:
                tested+=1
                assert N%(2*h-1)
    print(base,len(left),len(right),gcd(C,N-1),gcd(C,res),tested)
