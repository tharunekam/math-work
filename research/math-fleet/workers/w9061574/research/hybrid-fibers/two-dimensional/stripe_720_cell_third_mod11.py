"""Verify phase assignments on the (7,10) mod-11 class of the (5,25) sublattice."""
from math import lcm

from stripe_720_cell_assignments import check_projection, extend, fixed, local
from stripe_720_cell_deep_13 import main as base
from stripe_720_cell_full_1_19 import projected_pairs


def main():
    saved,rows,_,unfilled=base()
    assert not unfilled
    data=saved["read"]("cell-4011-720-third-mod11.json")
    target=next(c["source"] for c in saved["read"]("cell-4011-720-refinement.json")["cosets"]
                if c["coarse_xy"]==data["coset"]==[5,25])
    assert data["parent"]==[7,10]
    frontier={():fixed(target,*data["parent"],11)}
    period=lcm(saved["period"],*(r[1] for r in rows))
    for step in data["stages"]:
        q=step["split"]
        if q is not None:
            assert q in saved["primes"]
            selected=set(map(tuple,step["parents"]))
            assert len(selected)==len(step["parents"]) and selected<=frontier.keys()
            for p in sorted(selected):
                source=frontier.pop(p)
                rays=local(rows,source,saved["factors"])
                if [] in rays:
                    continue
                for x,y in projected_pairs(rays,q):
                    child=p+(x,y)
                    assert child not in frontier
                    frontier[child]=fixed(source,x,y,q)
        assert len(frontier)==step["before"]
        period=lcm(period,*(r[1] for r in step["rows"]))
        assert str(period)==step["period"]
        assert {q for q,_ in saved["factors"](period)}==set(saved["primes"])
        extend(rows,step["rows"],period,saved["factors"])
        for *coords,h in step["cases"]:
            assert h>0
            source=frontier.pop(tuple(coords))
            check_projection(local(rows,source,saved["factors"]),h,saved["primes"])
        assert len(frontier)==step["after"]
        print("New divisors",len(step["rows"]),"proven cells",len(step["cases"]),"remaining frontier",len(frontier))
    return saved,rows,frontier


if __name__=="__main__":
    main()
