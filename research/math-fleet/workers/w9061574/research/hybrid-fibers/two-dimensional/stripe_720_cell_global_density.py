"""Recompute the whole-stripe upper bound from fixed ordinary CRT assignments."""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path

from stripe_720_all_cells_density import tree_upper
from stripe_720_cell_assignments import fixed, local
from stripe_720_cell_full_1_19 import projected_pairs
from stripe_720_cell_later_splits import boxes, main as later
from stripe_720_hierarchy import image


def main():
    saved,rows,splits=later()
    report=saved["read"]("cell-4011-720-global-density.json")
    count=report["ordinary_primes"]
    # This receipt pins its CRT prefix even when new phase packets are appended.
    assert len(rows)>=count
    rows=rows[:count]
    assert len(rows)==len({r[0] for r in rows})==count
    m,N=int(saved["z"]["seed"]),int(saved["z"]["modulus"])
    for p,e,a,b,t,g in rows[1431:]:
        r=-pow(pow(g,t,p),-1,p)
        m+=N*((r-m)*pow(N,-1,p)%p)
        N*=p
        assert (m*pow(g,t,p)+1)%p==0
    assert 0<m<N and m>max(r[0] for r in rows)
    for n,key in [(m,"m"),(N,"modulus")]:
        text=str(n)
        assert len(text)==report[key+"_decimal_digits"]
        assert sha256(text.encode("ascii")).hexdigest()==report[key+"_sha256"]
    old=saved["read"]("deep-19-all-cells-density.json")["per_cell"]
    cells=saved["read"]("stripe-720-tree-density.json")["cases"]
    pencils=saved["read"]("stripe-720-conditional-pencils.json")
    refinement=saved["read"]("cell-4011-720-refinement.json")["cosets"]
    total=Fraction(0)
    ordinary=Fraction(0)
    for i,(e,oldcap,answer) in enumerate(zip(cells,old,report["per"],strict=True)):
        assert e["anchor"]==oldcap["anchor"]==answer["anchor"]
        def upper(src):
            return tree_upper(image(rows,src),e["tree"],saved["factors"])
        if e["anchor"]==[1131,720]:
            raw=cap=Fraction(0)
        else:
            raw=upper(e["source"])
            cap=min(raw,Fraction(oldcap["upper"]))
            unsigned=local(rows,e["source"],saved["factors"])
            parity=sorted(projected_pairs(unsigned,2))
            assert set(parity)=={(a,b) for a,b,v in answer["parity"]}
            vals=[]
            for a,b,v in answer["parity"]:
                k=upper(fixed(e["source"],a,b,2))
                assert str(k)==v
                vals.append(k)
            cap=min(cap,sum(vals)/4)
            if e["anchor"]==[4011,720]:
                parts=[]
                for c in refinement:
                    v=Fraction(0) if c["divisor"] or c["coarse_xy"]==[1,19] else upper(c["source"])
                    if c["coarse_xy"]==[5,25]:
                        target=c["source"]
                        supports=sorted(projected_pairs(local(rows,target,saved["factors"]),11))
                        assert set(supports)=={(x,y) for x,y,r in answer["eleven"]}
                        vals11=[]
                        stage=splits["stages"][0]
                        assert stage["coset"]==[5,25] and stage["split"]==[11,19]
                        # All secondary positions for the first class were proved in the prior replay.
                        original=rows[:4055]
                        allowed=boxes(original,target,11,19,saved["factors"])
                        required={a for a in allowed if a[:2]==(0,2)}
                        certified={tuple(a[:4]) for a in stage["cases"]}
                        assert len(required)==22 and required<=certified
                        for x,y,r in answer["eleven"]:
                            sub=Fraction(0) if (x,y)==(0,2) else upper(fixed(target,x,y,11))
                            assert str(sub)==r
                            vals11.append(sub)
                        v=min(v,sum(vals11)/121)
                    parts.append(v)
                assert list(map(str,parts))==answer["parts"]
                cap=min(cap,sum(parts)/245)
        assert str(raw)==answer["tree"] and str(cap)==answer["cap"]
        _,_,B,_,D=e["source"]
        weight=Fraction(1,B*D//4320**2*4320*6)
        ordinary+=weight*cap
        total+=weight*cap*Fraction(int(pencils["survival_ceiling_numerators"][i]),
                                   int(pencils["survival_ceiling_denominator"]))
    assert str(ordinary)==report["ordinary_gap"]
    assert str(total)==report["gap"] and str(1-total)==report["coverage"]
    print("Conditional whole-720-stripe coverage is at least",1-total)
    return total


if __name__=="__main__":
    main()
