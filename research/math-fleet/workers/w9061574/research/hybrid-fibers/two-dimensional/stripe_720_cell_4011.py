"""Verify the 245-coset refinement of the remaining (4011,720) stripe cell."""
from fractions import Fraction
from itertools import product
from pathlib import Path
from runpy import run_path

from stripe_720_all_cells_density import global_row, tree_upper
from stripe_720_hierarchy import image


def primary_support(rays, q):
    unary=[]
    for n,a,b,c in rays:
        if n<=1:
            continue
        h=n
        while h%q==0:
            h//=q
        if h==1:
            unary.append((n,a,b,c))
    scale=max((n for n,a,b,c in unary),default=1)
    assert scale%q==0
    return {(u%q,v%q) for u,v in product(range(scale),repeat=2)
            if all((a*u+b*v-c)%n!=0 for n,a,b,c in unary)}


def main():
    here=Path(__file__).resolve().parent
    checked=run_path(str(here/"stripe_720_deep19.py"))
    read=checked["read"]
    z=read("cell-4011-720-refinement.json")
    prior=read("deep-19-all-cells-density.json")
    rows=list(checked["rows"])
    primes=[p for path,_,_ in checked["packets"] for p,_,_ in checked["decoded"](path.name)[0]]
    assert len(primes)==2225
    for p,ray in zip(primes,checked["rays"][-len(primes):],strict=True):
        rows.append(global_row(p,ray,checked["period"],checked["z"]["source"],checked["factors"]))
    cell=next(c for c in read("stripe-720-tree-density.json")["cases"] if c["anchor"]==z["anchor"])
    k,l,B,C,D=cell["source"]
    assert cell["source"]==z["source"]
    local=image(rows,cell["source"])
    five=primary_support(local,5)
    assert five==set(product(range(5),z["allowed_vertical_mod5"]))
    seven=primary_support(local,7)
    assert seven==set(map(tuple,z["allowed_mod7"]))
    expected={(x,Y) for x,y in seven for Y in range(35)
              if Y%7==y and Y%5 in z["allowed_vertical_mod5"]}
    assert expected=={tuple(c["coarse_xy"]) for c in z["cosets"]}
    assert len(expected)==14
    total=Fraction(0)
    complete=0
    for c in z["cosets"]:
        x,Y=c["coarse_xy"]
        source=[k+B*x+C*Y,l+D*Y,7*B,(35*C)%(7*B),35*D]
        assert source==c["source"]
        if c["divisor"]:
            p=c["divisor"]
            _,e,a,b,t,_=next(r for r in rows if r[0]==p)
            xx,yy,b1,c1,d1=source
            assert a*b1%e==(a*c1+b*d1)%e==(a*xx+b*yy-t)%e==0
            upper=Fraction(0)
            complete+=1
        else:
            local_refined=image(rows,source)
            upper=tree_upper(local_refined,cell["tree"],checked["factors"])
            hull=z["source_hull17"]
            if c["coarse_xy"]==hull["coset"]:
                support=primary_support(local_refined,17)
                assert len(support)==hull["allowed_points"]
                assert all((a+14*b)%17==12 for a,b in support)
                xx,yy,b1,c1,d1=source
                assert [xx+12*b1,yy,17*b1,3*b1+c1,d1]==hull["smaller_source"]
        assert upper==Fraction(c["upper"])
        total+=upper
    assert complete==6 and total/245==Fraction(z["refined_ordinary_upper"])
    old=Fraction(z["previous_ordinary_upper"])
    data=read("stripe-720-conditional-pencils.json")
    index=data["old_cells"].index(z["anchor"])
    assert old==Fraction(prior["per_cell"][index]["upper"])
    pencil=Fraction(int(data["survival_ceiling_numerators"][index]),int(data["survival_ceiling_denominator"]))
    weight=Fraction(1,(B*D//4320**2)*4320*6)
    miss=Fraction(prior["global_missing_upper"])-(old-total/245)*weight*pencil
    assert str(miss)==z["combined_missing_upper"] and str(1-miss)==z["combined_coverage_lower"]
    print("Six of the fourteen candidate sublattices are already closed.")
    print("Remaining relative density in the coarse-source lattice:",total/245)
    print("Combined lower bound on covered 720-stripe density:",1-miss)


if __name__=="__main__":
    main()
