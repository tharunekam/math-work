"""Check a surviving exponent pair in every other coarse cell of the 720 stripe."""
from math import gcd
from pathlib import Path
from runpy import run_path

from stripe_720_deep19_crt import solve_ray


def main():
    here=Path(__file__).resolve().parent
    verified=run_path(str(here/"stripe_720_deep19.py"))
    read=verified["read"]
    cert=read("deep-19-other-witnesses.json")
    baseline=verified["z"]
    k,l,B,C,D=baseline["source"]
    m0=int(baseline["seed"])
    mp={p:m0%p for p,*_ in verified["rows"]}
    primes=[p for path,_,_ in verified["packets"] for p,_,_ in verified["decoded"](path.name)[0]]
    assert len(primes)==2225
    for p,ray in zip(primes,verified["rays"][-len(primes):],strict=True):
        u,v=solve_ray(ray)
        den=pow(2,k+B*u+C*v,p)*pow(3,l+D*v,p)%p
        mp[p]=-pow(den,-1,p)%p
    assert len(mp)==cert["ordinary_factors"]==3656
    cells={tuple(c["anchor"]):c["source"] for c in read("stripe-720-tree-density.json")["cases"]}
    del cells[1131,720]
    checks=0
    for w in cert["witnesses"]:
        k,l,B,C,D=cells.pop(tuple(w["anchor"]))
        u,v=map(int,w["source_coordinates"])
        assert min(u,v)>=0
        x,y=k+B*u+C*v,l+D*v
        assert [str(x),str(y)]==w["exponents"]
        for p,m in mp.items():
            assert (m*pow(2,x%(p-1),p)*pow(3,y%(p-1),p)+1)%p
            checks+=1
        # The map to (u,t) in k=267+288u, l=720t is invertible at
        # every prime coordinate q of the independent pencil extension.
        assert B%288==C%288==D%720==0
        det=(B//288)*(D//720)
        while (f:=gcd(det,verified["period"]))>1:
            det//=f
        assert det==1
    assert not cells and checks==cert["direct_checks"]==87744
    assert read("stripe-720-conditional-pencils.json")["minimum_missing_directions_per_cell"]==32
    print("All 24 remaining cells have explicit witnesses against the 3656 ordinary factors.")
    print("CRT lifts them past every independent pencil by choosing one of its allowed local pairs.")


if __name__=="__main__":
    main()
