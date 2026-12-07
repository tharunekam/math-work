"""Verify the first fresh square lift and its two compatible periodic divisors."""
import argparse
from fractions import Fraction
from math import gcd
from pathlib import Path
import json
import sys


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--full-gcd",action="store_true",help="recompute the exact 23 large integer gcds")
    full=ap.parse_args().full_gcd
    if hasattr(sys,"set_int_max_str_digits"):
        sys.set_int_max_str_digits(100_000)
    here=Path(__file__).resolve().parent
    get=lambda name:json.loads((here/name).read_text())
    h=get("stripe-720-hierarchy.json")
    z=get("stripe-720-first-fresh.json")
    sk,sl,B,C,D=z["source"]
    assert [sk,sl] in h["remaining"] and (B,C,D)==(302400,151200,302400)
    seed,modulus=int(h["seed"]),int(h["modulus"])
    initial_A=modulus
    assert [r[0] for r in z["gcd_profile"]]==list(range(1,24))
    for n,given,expected in z["gcd_profile"]:
        g=int(given)
        assert pow(2,B*n,g)==1 and pow(18,C*n,g)==1
        if full:
            assert gcd((1 << (B*n))-1,18**(C*n)-1)==g
        residual=g
        while (x:=gcd(residual,initial_A))>1:
            residual//=x
        assert residual==int(expected)
        assert residual==({22:235065601,23:391231}.get(n,1))
    degrees=[]
    hits=0
    for ext in z["extensions"]:
        p,e,a,b,c,g=ext["row"]
        assert all(p%q for q in range(2,1+int(p**0.5)))
        assert pow(g,e,p)==1 and pow(g,a,p)==2 and pow(g,b,p)==3
        local=e//gcd(e,gcd(a*B,a*C+b*D))
        assert local==ext["n"] and gcd(modulus,p)==1
        prev_seed,prev_A=seed,modulus
        residue=-pow(g,-c,p)%p
        seed+=modulus*((residue-seed)*pow(modulus,-1,p)%p)
        modulus*=p
        assert pow(2,B*local,p)==1 and pow(2,C*local,p)*pow(3,D*local,p)%p==1
        for u,v,k,l in ext["points"]:
            assert (sk+B*u+C*v,sl+D*v)==(k,l)
            assert gcd(pow(2,k,prev_A)*pow(3,l,prev_A)*prev_seed+1,prev_A)==1
            assert (pow(2,k,p)*pow(3,l,p)*seed+1)%p==0
            hits+=1
        degrees.append(local)
    assert seed==int(z["seed"]) and modulus==int(z["modulus"]) and seed>235065601
    assert gcd(*degrees)==1 and hits==7
    union=1-(1-Fraction(1,degrees[0]))*(1-Fraction(1,degrees[1]))
    assert union==Fraction(22,253)
    print("Fresh residual for lifts 1..21: 1; at 22: 235065601; at 23: 391231")
    print("Exact integer gcds recomputed:",full)
    print("Compatible CRT moduli 1431; newly protected witness pairs",hits)
    print("Area covered by the two new rows on the residual lattice",union)


if __name__=="__main__":
    main()
