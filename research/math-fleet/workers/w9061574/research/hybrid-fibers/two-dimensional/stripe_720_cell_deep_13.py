"""Replay residue-tree certificates beneath the second mod-11 class of the (5,25) sublattice."""
from math import lcm

from stripe_720_cell_assignments import check_projection, extend, fixed, local
from stripe_720_cell_expanded import main as prior
from stripe_720_cell_full_1_19 import projected_pairs
from stripe_720_cell_later_splits import boxes


def main():
    saved,rows,completed,_=prior()
    entry=saved["read"]("cell-4011-720-refinement.json")
    target=next(c["source"] for c in entry["cosets"] if c["coarse_xy"]==[5,25])
    result=saved["read"]("cell-4011-720-deep-13.json")
    parents=boxes(rows[:4055],target,11,19,saved["factors"])
    required={p for p in parents if p[:2]==(0,10) and p not in completed}
    assert required==set(map(tuple,result["parents"]))
    assert len(required)==7
    split=result["split"]
    assert split==13
    children={}
    for p in sorted(required):
        for x,y in sorted(projected_pairs(local(rows,parents[p],saved["factors"]),split)):
            children[p+(x,y)]=fixed(parents[p],x,y,split)
    assert len(children)==result["possible"]==187
    period=lcm(saved["period"],*(r[1] for r in rows[1431:]),*(r[1] for r in result["rows"]))
    assert str(period)==result["period"]
    assert {p for p,_ in saved["factors"](period)}==set(saved["primes"])
    extend(rows,result["rows"],period,saved["factors"])
    checked={}
    for *key,h in result["cases"]:
        pos=tuple(key)
        assert pos in children and pos not in checked and h>0
        check_projection(local(rows,children[pos],saved["factors"]),h,saved["primes"])
        checked[pos]=h
    remaining=set(children)-checked.keys()
    assert remaining==set(map(tuple,result["unfilled"]))
    full={p for p in required if all(v[:4]!=p for v in remaining)}
    assert not remaining and full==required
    # All second-level pairs for (0,10) were covered directly or among these seven parents.
    assert all(p in completed or p in full for p in parents if p[:2]==(0,10))
    print("Every exponent pair in the entire (0,10) mod-11 class is covered.")
    print(len(checked),"of",len(children),"tertiary boxes closed;",len(full),"whole parent boxes")
    return saved,rows,children,remaining


if __name__=="__main__":
    main()
