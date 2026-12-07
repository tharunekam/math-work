"""Replay larger primes, a parity subdivision and squared-coordinate phases in the (5,25) source."""
from math import lcm

from stripe_720_cell_assignments import check_projection, extend, fixed, local
from stripe_720_cell_full_1_19 import projected_pairs
from stripe_720_cell_later_splits import boxes, main as prior


def main():
    saved,rows,first=prior()
    data=saved["read"]("cell-4011-720-expanded.json")
    src=next(c["source"] for c in saved["read"]("cell-4011-720-refinement.json")["cosets"]
             if c["coarse_xy"]==data["coset"]==[5,25])
    old=rows[:data["ordinary_4055"]]
    assert len(old)==4055 and data["first"]==[11,19]
    allowed=boxes(old,src,*data["first"],saved["factors"])
    completed={tuple(c[:4]) for c in first["stages"][0]["cases"]}
    initial=set(completed)
    assert len(initial)==29 and len(rows)==4406 and len(allowed)==212
    period=saved["period"]
    covered_parity={}
    for step in data["stages"]:
        kind=step["label"]
        extra=step["rows"]
        if kind=="parity":
            parents=set(map(tuple,step["parents"]))
            assert parents<=allowed.keys()-completed
            remaining={pos:projected_pairs(local(rows,allowed[pos],saved["factors"]),2) for pos in parents}
            assert sum(map(len,remaining.values()))==step["possible_parity"]
        elif kind=="squared-coordinate":
            period=lcm(period,*(r[1] for r in extra))
            assert str(period)==step["period"]
            # The factors function fails on every prime outside the thirteen ordinary coordinates.
            assert set(q for q,_ in saved["factors"](period))==set(saved["primes"])
        else:
            assert kind=="larger-primes" and step["offset"]==351
        extend(rows,extra,period,saved["factors"])
        for case in step["cases"]:
            pos=tuple(case[:4])
            h=case[-1]
            assert pos in allowed and h>0
            locus=allowed[pos]
            if kind=="parity":
                x,y=case[4:6]
                assert len(case)==7 and (x,y) in remaining[pos]
                assert (x,y) not in covered_parity.setdefault(pos,set())
                covered_parity[pos].add((x,y))
                locus=fixed(locus,x,y,2)
            else:
                assert len(case)==5 and pos not in completed
                completed.add(pos)
            check_projection(local(rows,locus,saved["factors"]),h,saved["primes"])
        if kind=="parity":
            finished={p for p in parents if covered_parity.get(p,set())==remaining[p]}
            assert len(finished)==step["full_secondary"]
        print(kind,"validated",len(extra),"distinct additional primes and",len(step["cases"]),"closed projections")
    print("Direct closures",len(completed),"of",len(allowed),"secondary positions")
    return saved,rows,completed,covered_parity


if __name__=="__main__":
    main()
