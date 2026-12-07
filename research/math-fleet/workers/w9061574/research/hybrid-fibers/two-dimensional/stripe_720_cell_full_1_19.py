"""Prove all 74 primary 17/13 boxes on the remaining nine mod-17 pairs."""
from itertools import product
from pathlib import Path

from stripe_720_cell_assignments import check_projection, extend, fixed, local, main as assignments, restrict


def projected_pairs(rays,q):
    unary=[r[0] for r in rays if len(r)==1 and r[0][0]==q]
    size=max((t[1] for t in unary),default=q)
    assert size%q==0
    return {(u%q,v%q) for u,v in product(range(size),repeat=2)
            if all((a*u+b*v-c)%n for _,n,a,b,c in unary)}


def compatible(x,p,y,q):
    z=x+p*((y-x)*pow(p,-1,q)%q)
    assert z%p==x and z%q==y
    return z


def main():
    saved,rows,source=assignments()
    z=saved["read"]("cell-4011-720-full-1-19.json")
    assert z["source"]==source
    old=saved["read"]("cell-4011-720-assignments.json")["stages"]
    first=old[0]
    assert first["q"]==17
    starting=local(rows[:-sum(len(s["rows"]) for s in old)],source,saved["factors"])
    parents=[(x,y) for x,y in product(range(17),repeat=2) if [] not in restrict(starting,17,x,y)]
    assert len(parents)==z["parents"]==11
    completed={r[0] for r in first["cases"]}
    assert completed==set(z["closed_parent_indices"])
    before=local(rows,source,saved["factors"])
    boxes={(i,u,v) for i,(x,y) in enumerate(parents) if i not in completed
           for u,v in projected_pairs(restrict(before,17,x,y),13)}
    schedule={(i,u,v):h for i,u,v,h in z["cases"]}
    assert len(schedule)==len(z["cases"])==len(boxes)==74 and set(schedule)==boxes
    extend(rows,z["rows"],saved["period"],saved["factors"])
    assert len(z["rows"])==337
    for (i,u,v),h in schedule.items():
        x,y=parents[i]
        refined=fixed(source,compatible(x,17,u,13),compatible(y,17,v,13),17*13)
        assert h>0
        check_projection(local(rows,refined,saved["factors"]),h,saved["primes"])
    print("Every pair on the (1,19) sublattice is covered by one of",len(rows),"proper divisors.")
    return saved,rows


if __name__=="__main__":
    main()
