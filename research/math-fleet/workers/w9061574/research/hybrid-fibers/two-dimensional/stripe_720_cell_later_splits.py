"""Replay a partial or complete two-prime subdivision after the 74-box cover."""
from itertools import product
from pathlib import Path

from stripe_720_cell_assignments import check_projection, extend, fixed, local
from stripe_720_cell_full_1_19 import main as first_full, projected_pairs


def boxes(rows, source, q, r, factors):
    assert q!=r
    old=local(rows,source,factors)
    xs=sorted(projected_pairs(old,q))
    out={}
    for x,y in xs:
        first=fixed(source,x,y,q)
        restricted=local(rows,first,factors)
        if [] in restricted:
            continue
        for u,v in sorted(projected_pairs(restricted,r)):
            out[x,y,u,v]=fixed(first,u,v,r)
    return out


def apply(saved, rows, data):
    earlier=saved["read"]("cell-4011-720-refinement.json")
    for stage in data["stages"]:
        target=next(c for c in earlier["cosets"] if c["coarse_xy"]==stage["coset"])
        src=target["source"]
        q,r=stage["split"]
        allowed=boxes(rows,src,q,r,saved["factors"])
        assert len(allowed)==stage["available"]
        index={(x,y,u,v):h for x,y,u,v,h in stage["cases"]}
        assert len(index)==len(stage["cases"]) and set(index)<=set(allowed)
        if stage["complete"]:
            assert set(index)==set(allowed)
        extend(rows,stage["rows"],saved["period"],saved["factors"])
        for location,h in index.items():
            assert h>0
            check_projection(local(rows,allowed[location],saved["factors"]),h,saved["primes"])
        print(stage["coset"],len(index),"of",len(allowed),"subcells closed")


def main():
    saved,rows=first_full()
    data=saved["read"]("cell-4011-720-later-splits.json")
    apply(saved,rows,data)
    return saved,rows,data


if __name__=="__main__":
    main()
