"""Independently replace the last 22 small prime phases by two order-551 primes."""
from hashlib import sha256
from math import isqrt
from pathlib import Path
from runpy import run_path

from stripe_720_deep19_crt import join, solve_ray


def main():
    directory = Path(__file__).resolve().parent
    checked = run_path(str(directory/"stripe_720_deep19.py"))
    spec = checked["read"]("deep-19-alternative-551.json")
    packs = checked["packets"]
    phases = [p for path, _, _ in packs for p, _, _ in checked["decoded"](path.name)[0]]
    removed = {p for p, _, _ in checked["decoded"]("deep-19-29-case-29.b64")[0]}
    assert len(removed) == 22
    original = checked["rays"][:-len(phases)]
    by_prime = [(p, r) for p, r in zip(phases, checked["rays"][-len(phases):], strict=True) if p not in removed]
    k, l, B, C, D = checked["z"]["source"]
    period = checked["period"]
    m, M = int(checked["z"]["seed"]), int(checked["z"]["modulus"])
    for row, (u,v) in zip(spec["replacement_primes"],spec["secondary_points"],strict=True):
        p,A,S = row["p"],row["inner_coefficients"][0],row["direction19"]
        assert 3 < p and all(p%r for r in range(2,isqrt(p)+1))
        assert p not in checked["used"] and M%p and pow(2,period,p) == pow(3,period,p) == 1
        a,b = pow(2,B,p),pow(2,C,p)*pow(3,D,p)%p
        z,w = pow(a,29,p),pow(b,19,p)
        assert z!=1 and pow(z,19,p)==1 and pow(b,29,p)==pow(z,S,p)
        assert w!=1 and pow(w,29,p)==1 and pow(a,19,p)==pow(w,A,p)
        x,y=spec["primary19"]
        assert (x+S*y)%19==row["phase19"] and (A*u+v)%29==row["inner_phase"]
        by_prime.append((p,[(19,19,1,S,row["phase19"]),(29,29,A,1,row["inner_phase"])]))
    assert len(by_prime) == spec["new_primes"] == 2205
    rays = original+[r for _,r in by_prime]
    for _, secondary, parent, cases, _ in checked["case_tables"]:
        if parent is None:
            for i,H in cases:
                checked["check_projection"](checked["restrict"](rays,*checked["orig"][i]),H,i)
        else:
            local=checked["restrict"](rays,*checked["orig"][parent])
            assert all(n==secondary for ray in local for p,n,a,b,c in ray if p==secondary)
            table=dict(cases)
            if parent==29:
                for x,y in spec["secondary_points"]:
                    table[secondary*x+y]=1
            for j in range(secondary**2):
                x,y=divmod(j,secondary)
                checked["check_projection"](checked["restrict"](local,x,y,secondary),table.get(j,1),(parent,j))
    for p, ray in by_prime:
        u,v=solve_ray(ray)
        den=pow(2,k+B*u+C*v,p)*pow(3,l+D*v,p)%p
        m=join(m,M,-pow(den,-1,p),p)
        M*=p
        assert (m*den+1)%p==0
    for value,key in ((m,"multiplier"),(M,"modulus")):
        decimal=str(value)
        assert len(decimal)==spec[key+"_digits"] and sha256(decimal.encode()).hexdigest()==spec[key+"_sha256"]
    print("Alternative full-cell certificate verified with 2205 fresh primes; both final factors have local order 551.")


if __name__ == "__main__":
    main()
