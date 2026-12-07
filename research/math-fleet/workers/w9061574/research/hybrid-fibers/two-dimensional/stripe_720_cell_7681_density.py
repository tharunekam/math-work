"""Replay the 7,681-factor numerical CRT and whole-stripe mass bound."""
from fractions import Fraction
from hashlib import sha256
from math import lcm

from stripe_720_all_cells_density import tree_upper
from stripe_720_cell_assignments import fixed,local
from stripe_720_cell_deep_13 import main as deep
from stripe_720_cell_full_1_19 import projected_pairs
from stripe_720_cell_later_splits import boxes
from stripe_720_hierarchy import image


def main():
    saved,rows,_,remaining=deep()
    data=saved["read"]("cell-4011-720-7681-density.json")
    assert not remaining and len(rows)==data["ordinary_primes"]==7681
    cap0=saved["read"]("cell-4011-720-global-density.json")["per"]
    pencil=saved["read"]("stripe-720-conditional-pencils.json")
    cells=saved["read"]("stripe-720-tree-density.json")["cases"]
    translate=saved["read"]("cell-4011-720-refinement.json")["cosets"]
    old=saved["z"]
    m,N=int(old["seed"]),int(old["modulus"])
    for p,e,a,b,c,g in rows[1431:]:
        target=-pow(pow(g,c,p),-1,p)
        m+=N*((target-m)*pow(N,-1,p)%p)
        N*=p
        assert (m*pow(g,c,p)+1)%p==0
    assert 0<m<N and m>max(x[0] for x in rows)
    for key,num in [("m",m),("modulus",N)]:
        text=str(num)
        assert len(text)==data[key+"_digits"]
        assert sha256(text.encode()).hexdigest()==data[key+"_sha256"]
    period=lcm(saved["period"],*(r[1] for r in rows))
    assert period==19*saved["period"] and str(period)==data["prospective_period"]
    ordinary=Fraction(0)
    missing=Fraction(0)
    for i,(e,res,previous) in enumerate(zip(cells,data["per"],cap0,strict=True)):
        assert e["anchor"]==res["anchor"]==previous["anchor"]
        def upper(src):
            return tree_upper(image(rows,src),e["tree"],saved["factors"])
        if e["anchor"]==[1131,720]:
            raw=Fraction(0)
        else:
            raw=upper(e["source"])
        cap=min(raw,Fraction(previous["cap"]))
        if "ternary" in res:
            support=projected_pairs(local(rows,e["source"],saved["factors"]),3)
            assert support=={(x,y) for x,y,_ in res["ternary"]}
            weighted=Fraction(0)
            for x,y,f in res["ternary"]:
                value=upper(fixed(e["source"],x,y,3))
                assert str(value)==f
                weighted+=value/9
            cap=min(cap,weighted)
        if "parts" in res:
            assert e["anchor"]==[4011,720]
            parts=[]
            for c in translate:
                value=Fraction(0) if c["divisor"] or c["coarse_xy"]==[1,19] else upper(c["source"])
                if c["coarse_xy"]==[5,25]:
                    S=c["source"]
                    support=projected_pairs(local(rows,S,saved["factors"]),11)
                    assert support=={(x,y) for x,y,_ in res["eleven"]}
                    initial=boxes(rows[:4055],S,11,19,saved["factors"])
                    first=saved["read"]("cell-4011-720-later-splits.json")["stages"][0]
                    assert {p for p in initial if p[:2]==(0,2)}<={tuple(r[:4]) for r in first["cases"]}
                    count=Fraction(0)
                    for x,y,f in res["eleven"]:
                        sub=Fraction(0) if (x,y) in [(0,2),(0,10)] else upper(fixed(S,x,y,11))
                        assert str(sub)==f
                        count+=sub/121
                    value=min(value,count)
                parts.append(value)
            assert list(map(str,parts))==res["parts"]
            cap=min(cap,sum(parts)/245)
        assert str(raw)==res["tree"] and str(cap)==res["cap"]
        _,_,B,_,D=e["source"]
        weight=Fraction(1,B*D//4320**2*4320*6)
        ordinary+=weight*cap
        missing+=weight*cap*Fraction(int(pencil["survival_ceiling_numerators"][i]),
                                     int(pencil["survival_ceiling_denominator"]))
    assert str(ordinary)==data["ordinary_gap"]
    assert str(missing)==data["gap"] and str(1-missing)==data["coverage"]
    print("Missed fraction of the whole 720 stripe at most",missing)
    print("Ordinary CRT multiplier and modulus have",data["m_digits"],"digits")


if __name__=="__main__":
    main()
