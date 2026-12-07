"""Recompute the 134 new ordinary prime phases and the certified 720-stripe density."""
from fractions import Fraction
from hashlib import sha256
from math import lcm
from pathlib import Path
import sys

from stripe_720_cell_assignments import extend, fixed, local
from stripe_720_cell_full_1_19 import projected_pairs
from stripe_720_power_centers_export import load_rows
from stripe_720_compressed_tree import tree_upper_compressed


def main():
    if hasattr(sys,"set_int_max_str_digits"):
        sys.set_int_max_str_digits(1000000)
    saved,rows=load_rows(Path(__file__).resolve().parent)
    read=saved["read"]
    packet=read("stripe-720-cross-cell-134.json")
    previous=read("stripe-720-cross-cell-54.json")["caps"]
    cells=read("stripe-720-tree-density.json")["cases"]
    pencil=read("stripe-720-conditional-pencils.json")
    period=lcm(saved["period"],*(r[1] for r in rows),*(r[1] for r in packet["rows"]))
    assert str(period)==packet["period"] and len(packet["rows"])==134
    assert set(q for q,_ in saved["factors"](period))==set(saved["primes"])
    extend(rows,packet["rows"],period,saved["factors"])
    assert len(rows)==packet["ordinary_primes"]==7869
    m,N=int(saved["z"]["seed"]),int(saved["z"]["modulus"])
    for p,e,a,b,c,g in rows[1431:]:
        target=-pow(pow(g,c,p),-1,p)
        m+=N*((target-m)*pow(N,-1,p)%p)
        N*=p
        assert (m*pow(g,c,p)+1)%p==0
    assert max(r[0] for r in rows)<m<N
    for key,n in [("m",m),("N",N)]:
        s=str(n)
        assert len(s)==packet[key+"_digits"] and sha256(s.encode()).hexdigest()==packet[key+"_sha256"]
    gap=ordinary=Fraction(0)
    for i,(cell,old,new) in enumerate(zip(cells,previous,packet["caps"],strict=True)):
        assert cell["anchor"]==old["anchor"]==new["anchor"]
        cap=Fraction(old["cap"])
        if "ternary" in new:
            domains=projected_pairs(local(rows,cell["source"],saved["factors"]),3)
            assert domains=={(a,b) for a,b,_ in new["ternary"]}
            refined=Fraction(0)
            for a,b,f in new["ternary"]:
                source=fixed(cell["source"],a,b,3)
                upper=tree_upper_compressed(local(rows,source,saved["factors"]),cell["tree"])
                assert str(upper)==f
                refined+=upper/9
            cap=min(cap,refined)
        assert str(cap)==new["cap"]
        _,_,B,_,D=cell["source"]
        w=Fraction(1,B*D//4320**2*4320*6)
        ordinary+=w*cap
        gap+=w*cap*Fraction(int(pencil["survival_ceiling_numerators"][i]),
                            int(pencil["survival_ceiling_denominator"]))
    assert str(ordinary)==packet["ordinary_gap"] and str(gap)==packet["gap"]
    assert str(1-gap)==packet["coverage"]
    print("Missed share of all 720-stripe pairs at most",gap)
    return saved,rows


if __name__=="__main__":
    main()
