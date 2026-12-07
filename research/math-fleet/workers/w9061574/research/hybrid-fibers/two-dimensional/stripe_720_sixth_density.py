"""Verify the 12,575-prime CRT and the sixth-period refinements of twelve stripe cells."""
from fractions import Fraction
from hashlib import sha256
from math import lcm
from pathlib import Path
import sys

from stripe_720_cell_assignments import extend, fixed, local
from stripe_720_cell_full_1_19 import projected_pairs
from stripe_720_compressed_tree import tree_upper_compressed
from stripe_720_power_centers_export import load_rows


def main():
    if hasattr(sys,"set_int_max_str_digits"):
        sys.set_int_max_str_digits(1000000)
    saved,rows=load_rows(Path(__file__).resolve().parent)
    read=saved["read"]
    z=read("stripe-720-sixth-density.json")
    prior=read("stripe-720-cross-cell-134.json")
    earlier=read("cell-4011-720-third-mod11.json")["stages"][:z["stages_used"]]
    assert len(earlier)==7 and [len(s["rows"]) for s in earlier]==z["stage_rows"]
    extra=[r for step in earlier for r in step["rows"]]
    digest=sha256()
    for r in extra:
        digest.update((" ".join(map(str,r))+"\n").encode("ascii"))
    assert digest.hexdigest()==z["stage_prefix_sha256"]
    new=prior["rows"]+extra
    period=lcm(saved["period"],*(r[1] for r in rows),*(r[1] for r in new))
    assert str(period)==z["period"] and set(q for q,_ in saved["factors"](period))==set(saved["primes"])
    extend(rows,new,period,saved["factors"])
    assert len(rows)==z["ordinary_primes"]==12575
    m,N=int(saved["z"]["seed"]),int(saved["z"]["modulus"])
    for p,e,a,b,c,g in rows[1431:]:
        r=-pow(pow(g,c,p),-1,p)
        m+=N*((r-m)*pow(N,-1,p)%p)
        N*=p
    assert max(r[0] for r in rows)<m<N
    for k,v in (("m",m),("N",N)):
        s=str(v)
        assert len(s)==z[k+"_digits"] and sha256(s.encode()).hexdigest()==z[k+"_sha256"]
    cells=read("stripe-720-tree-density.json")["cases"]
    pencils=read("stripe-720-conditional-pencils.json")
    gap=ordinary=Fraction(0)
    refined=parts=0
    for i,(cell,previous,newcap) in enumerate(zip(cells,prior["caps"],z["caps"],strict=True)):
        assert cell["anchor"]==previous["anchor"]==newcap["anchor"]
        cap=Fraction(previous["cap"])
        if "sixth" in newcap:
            refined+=1
            rays=local(rows,cell["source"],saved["factors"])
            p2,p3=projected_pairs(rays,2),projected_pairs(rays,3)
            pairs={((3*a+4*c)%6,(3*b+4*d)%6) for a,b in p2 for c,d in p3}
            assert pairs=={(x,y) for x,y,_ in newcap["sixth"]}
            value=Fraction(0)
            for x,y,record in newcap["sixth"]:
                source=fixed(cell["source"],x,y,6)
                estimate=tree_upper_compressed(local(rows,source,saved["factors"]),cell["tree"])
                assert str(estimate)==record
                value+=estimate/36
                parts+=1
            cap=min(cap,value)
        assert str(cap)==newcap["cap"]
        _,_,B,_,D=cell["source"]
        weight=Fraction(1,B*D//4320**2*4320*6)
        ordinary+=weight*cap
        gap+=weight*cap*Fraction(int(pencils["survival_ceiling_numerators"][i]),
                                 int(pencils["survival_ceiling_denominator"]))
    assert (refined,parts)==(12,335)
    assert str(ordinary)==z["ordinary_gap"] and str(gap)==z["gap"] and str(1-gap)==z["coverage"]
    print("Confirmed all",parts,"local transfer counts; entire 720-stripe missed share at most",gap)


if __name__=="__main__":
    main()
