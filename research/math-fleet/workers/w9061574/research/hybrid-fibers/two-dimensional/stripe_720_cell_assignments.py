"""Replay CRT assignments for the (1,19) sublattice of the (4011,720) hole."""
from itertools import product
from math import gcd, isqrt
from pathlib import Path
from runpy import run_path

from stripe_720_all_cells_density import global_row
from stripe_720_hierarchy import image


def baseline(here):
    checked = run_path(str(here / "stripe_720_deep19.py"))
    rows = list(checked["rows"])
    primes = [p for file, _, _ in checked["packets"]
              for p, _, _ in checked["decoded"](file.name)[0]]
    assert len(primes) == 2225
    for p, r in zip(primes, checked["rays"][-2225:], strict=True):
        rows.append(global_row(p, r, checked["period"], checked["z"]["source"], checked["factors"]))
    assert len(rows) == len({row[0] for row in rows}) == 3656
    return checked, rows


def extend(rows, extra, period, factors):
    used = {r[0] for r in rows}
    for p, e, a, b, t, g in extra:
        assert p not in used and p > 3 and all(p % i for i in range(2, isqrt(p) + 1))
        assert e > 0 and period % e == (p-1) % e == 0
        assert all(0 <= i < e for i in (a, b, t))
        assert pow(g, e, p) == 1 and all(pow(g, e//q, p) != 1 for q, _ in factors(e))
        assert pow(g, a, p) == 2 and pow(g, b, p) == 3
        # CRT prescribes the unique nonzero m = -g^(-t) (mod p).
        used.add(p)
        rows.append((p, e, a, b, t, g))


def local(rows, source, factors):
    return [[(q,h,a%h,b%h,c%h) for q,h in factors(n)] for n,a,b,c in image(rows, source)]


def fixed(source, x, y, q):
    k,l,B,C,D=source
    return [k+B*x+C*y,l+D*y,q*B,q*C,q*D]


def check_projection(rays, h, primes):
    if [] in rays:
        return
    margins=[]
    for q in primes:
        unary=[row[0] for row in rays if len(row)==1 and row[0][0]==q]
        n=max((t[1] for t in unary),default=1)
        s=gcd(n,h)
        possible={(u%s,v%s) for u,v in product(range(n),repeat=2)
                  if all((a*u+b*v-c)%vmod for _,vmod,a,b,c in unary)}
        margins.append((s,possible))
    full=[r for r in rays if len(r)>1 and all(h%t[1]==0 for t in r)]
    for u,v in product(range(h),repeat=2):
        assert any((u%s,v%s) not in sup for s,sup in margins) or any(
            all((a*u+b*v-c)%n==0 for _,n,a,b,c in row) for row in full),(h,u,v)


def restrict(rays, q, x, y):
    assert all(n==q for row in rays for j,n,a,b,c in row if j==q)
    return [[t for t in r if t[0]!=q] for r in rays
            if all((a*x+b*y-c)%n==0 for j,n,a,b,c in r if j==q)]


def main():
    here=Path(__file__).resolve().parent
    saved,rows=baseline(here)
    get=saved["read"]
    data=get("cell-4011-720-assignments.json")
    previous=get("cell-4011-720-refinement.json")
    source=next(c["source"] for c in previous["cosets"] if c["coarse_xy"]==[1,19])
    smaller=previous["source_hull17"]["smaller_source"]
    for stage in data["stages"]:
        src=source if stage["q"]==17 else smaller
        assert stage["source"]==src
        q=stage["q"]
        before=local(rows,src,saved["factors"])
        points=[(u,v) for u,v in product(range(q),repeat=2) if [] not in restrict(before,q,u,v)]
        assert len(points)==stage["initial_positions"]
        extend(rows,stage["rows"],saved["period"],saved["factors"])
        after=local(rows,src,saved["factors"])
        for i,h,x,y in stage["cases"]:
            assert (x,y)==points[i] and h>0 and h%q
            check_projection(restrict(after,q,x,y),h,saved["primes"])
        print("Prime",q,"independently closed classes:",len(stage["cases"]),"of",len(points))
    return saved,rows,source


if __name__=="__main__":
    main()
