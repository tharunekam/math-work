"""Verify the 54 globally compatible prime phases selected on the largest coarse gaps."""
from fractions import Fraction
from hashlib import sha256
from math import lcm

from stripe_720_all_cells_density import tree_upper
from stripe_720_cell_assignments import extend,fixed,local
from stripe_720_cell_deep_13 import main as base
from stripe_720_cell_full_1_19 import projected_pairs
from stripe_720_hierarchy import image


def main():
    saved,rows,_,remaining=base()
    assert not remaining and len(rows)==7681
    z=saved["read"]("stripe-720-cross-cell-54.json")
    previous=saved["read"]("cell-4011-720-7681-density.json")["per"]
    cells=saved["read"]("stripe-720-tree-density.json")["cases"]
    pencil=saved["read"]("stripe-720-conditional-pencils.json")
    period=lcm(saved["period"],*(r[1] for r in rows),*(r[1] for r in z["rows"]))
    assert str(period)==z["period"] and {q for q,_ in saved["factors"](period)}==set(saved["primes"])
    assert len(z["rows"])==54
    extend(rows,z["rows"],period,saved["factors"])
    assert len(rows)==z["ordinary_primes"]==7735
    m,N=int(saved["z"]["seed"]),int(saved["z"]["modulus"])
    for p,e,a,b,c,g in rows[1431:]:
        w=-pow(pow(g,c,p),-1,p)
        m+=N*((w-m)*pow(N,-1,p)%p)
        N*=p
        assert (m*pow(g,c,p)+1)%p==0
    for key,n in [("m",m),("N",N)]:
        s=str(n)
        assert len(s)==z[key+"_digits"] and sha256(s.encode()).hexdigest()==z[key+"_sha256"]
    assert max(r[0] for r in rows)<m<N
    ordinary=missing=Fraction(0)
    for i,(e,old,new) in enumerate(zip(cells,previous,z["caps"],strict=True)):
        assert e["anchor"]==old["anchor"]==new["anchor"]
        cap=Fraction(old["cap"])
        if "ternary" in new:
            domains=projected_pairs(local(rows,e["source"],saved["factors"]),3)
            assert domains=={(x,y) for x,y,_ in new["ternary"]}
            upper=Fraction(0)
            for x,y,f in new["ternary"]:
                source=fixed(e["source"],x,y,3)
                u=tree_upper(image(rows,source),e["tree"],saved["factors"])
                assert str(u)==f
                upper+=u/9
            cap=min(cap,upper)
        assert str(cap)==new["cap"]
        _,_,B,_,D=e["source"]
        w=Fraction(1,B*D//4320**2*4320*6)
        ordinary+=w*cap
        missing+=w*cap*Fraction(int(pencil["survival_ceiling_numerators"][i]),
                                int(pencil["survival_ceiling_denominator"]))
    assert str(ordinary)==z["ordinary_gap"] and str(missing)==z["gap"]
    assert str(1-missing)==z["coverage"]
    print("Missed share of the entire 720 stripe at most",missing)
    return saved,rows


if __name__=="__main__":
    main()
