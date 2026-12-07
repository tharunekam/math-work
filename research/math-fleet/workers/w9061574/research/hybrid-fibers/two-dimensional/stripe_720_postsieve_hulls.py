"""Verify the exact affine hull of every current 720-stripe residual cell."""
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
import json
import sys

from stripe_720_closed import checked_rows


def main():
    if hasattr(sys,"set_int_max_str_digits"):
        sys.set_int_max_str_digits(1_000_000)
    here = Path(__file__).resolve().parent
    read = lambda x: json.loads((here/x).read_text())
    z = read("stripe-720-postsieve-hulls.json")
    fresh = read(z["baseline"])
    A,m = int(fresh["modulus"]),int(fresh["seed"])
    tree = read("stripe-720-tree-density.json")
    rows = read("stripe-720-density.json")["rows"]
    for stage in read("stripe-720-closed-cells.json")["extensions"]:
        rows += checked_rows(stage)
    rows += read("stripe-720-hierarchy.json")["extra_rows"]
    rows += [x["row"] for x in fresh["extensions"]]
    assert len(rows)==1431 and len(z["cases"])==len(tree["cases"])==25
    earlier = read("stripe-720-power-grids.json")
    L = int(earlier["period"])
    old_primes = [p for p,e in earlier["period_factorization"]]
    assert L == lcm(*(row[1] for row in rows))
    # Exact generator order makes each row an equivalence at its prime.
    for p,e,a,b,c,g in rows:
        assert pow(g,e,p)==1
        assert all(pow(g,e//q,p)!=1 for q in old_primes if e%q==0)
        assert pow(g,a,p)==2 and pow(g,b,p)==3 and (m*pow(g,c,p)+1)%p==0

    seen = set()
    npoints = 0
    for data,cell in zip(z["cases"],tree["cases"],strict=True):
        assert data["anchor"]==cell["anchor"]
        k,l,B,C,D = cell["source"]
        periods = []
        for p,e,a,b,c,g in rows:
            h = gcd(e,gcd(a*B,a*C+b*D))
            if (c-a*k-b*l)%h==0:
                periods.append(e//h)
        P = lcm(*periods)
        assert P==int(data["period"]) and L%P==0
        points = [tuple(map(int,w)) for w in data["points"]]
        for u,v in points:
            assert 0<=u<P and 0<=v<P
            x,y = k+B*u+C*v,l+D*v
            assert gcd(pow(2,x,A)*pow(3,y,A)*m+1,A)==1
        diff = [(u-points[0][0],v-points[0][1]) for u,v in points[1:]]
        assert gcd(P,*(a*d-b*c for (a,b),(c,d) in combinations(diff,2)))==1
        npoints += len(points)
        # The affine map from these source coordinates to (u,t) on the
        # common k=267+288u, l=720t grid is invertible at every q coprime to L.
        assert B%288==C%288==D%720==0
        det = (B//288)*(D//720)
        while (h:=gcd(det,L))>1:
            det //= h
        assert det==1
        key = "/".join(map(str,(B,C,D)))
        if key in seen:
            continue
        seen.add(key)
        x = (1<<B)-1
        G = gcd(x,(pow(2,C,x)*pow(3,D,x))%x-1)
        assert G==int(z["generator_gcds"][key])
        while (h:=gcd(G,A))>1:
            G //= h
        assert G==1
    assert seen==set(z["generator_gcds"]) and npoints==79
    assert read("stripe-720-conditional-pencils.json")["minimum_missing_directions_per_cell"]==z["minimum_missing_directions"]==32
    print("79 actual witnesses span the full 25 residual affine lattices.")
    print("All seven complete generator gcds have zero fresh prime factors.")


if __name__ == "__main__":
    main()
