"""Apply the canonical 2,225 additional factors to the other 24 stripe cells."""
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, isqrt, prod
from pathlib import Path
from runpy import run_path

from stripe_720_deep19_crt import solve_ray
from stripe_720_hierarchy import image


def global_row(p, phase, period, source, factors):
    k,l,B,C,D = source
    u,v = solve_ray(phase)
    target = pow(2,k+B*u+C*v,p)*pow(3,l+D*v,p)%p
    e = gcd(period,p-1)
    for r,_ in factors(e):
        while e%r==0 and pow(2,e//r,p)==pow(3,e//r,p)==1:
            e//=r
    primes=[r for r,_ in factors(e)]
    g=3
    while any(pow(g,e//r,p)==1 for r in primes):
        g=g*2%p
    n=isqrt(e)+1
    baby={}
    t=1
    for j in range(n):
        baby.setdefault(t,j)
        t=t*g%p
    jump=pow(g,-n,p)
    def log(t):
        value=t
        for i in range(n+1):
            if value in baby:
                result=(i*n+baby[value])%e
                assert pow(g,result,p)==t
                return result
            value=value*jump%p
        raise ValueError("value outside prime image")
    return (p,e,log(2),log(3),log(target),g)


def tree_upper(rays, edges, factors):
    adjacency=defaultdict(list)
    pair_tests={}
    for x,y in edges:
        adjacency[x].append(y)
        adjacency[y].append(x)
        pair_tests[tuple(sorted((x,y)))]=[]
    unary=defaultdict(list)
    sizes={p:1 for p in adjacency}
    for n,a,b,c in rays:
        if n==1:
            return Fraction(0)
        tests=[(p,h,a%h,b%h,c%h) for p,h in factors(n)]
        if len(tests)==1:
            unary[tests[0][0]].append(tests[0])
        elif len(tests)==2 and tuple(t[0] for t in tests) in pair_tests:
            pair_tests[tuple(t[0] for t in tests)].append(tests)
        else:
            continue
        for p,h,_,_,_ in tests:
            sizes[p]=max(sizes[p],h)
    points={}
    for p,n in sizes.items():
        points[p]=[(u,v) for u in range(n) for v in range(n)
                   if all((a*u+b*v-c)%h for _,h,a,b,c in unary[p])]
        if not points[p]:
            return Fraction(0)
    masks={}
    for (p,q),tests in pair_tests.items():
        for j,(lhs,rhs) in enumerate(((p,q),(q,p))):
            table=[]
            for u,v in points[lhs]:
                wanted=0
                for i,t in enumerate(tests):
                    _,h,a,b,c=t[j]
                    if (a*u+b*v-c)%h==0:
                        wanted|=1<<i
                table.append(wanted)
            masks[lhs,rhs]=table
    def count(p,parent):
        weights=[1]*len(points[p])
        for q in adjacency[p]:
            if q==parent:
                continue
            child=count(q,p)
            cache={}
            for i,mask in enumerate(masks[p,q]):
                if mask not in cache:
                    cache[mask]=sum(weight for match,weight in child.items() if not mask&match)
                weights[i]*=cache[mask]
        if parent is None:
            return sum(weights)
        grouped=Counter()
        for mask,weight in zip(masks[p,parent],weights,strict=True):
            grouped[mask]+=weight
        return grouped
    assert len(edges)+1==len(sizes)
    return Fraction(count(next(iter(sizes)),None),prod(n*n for n in sizes.values()))


def main():
    folder=Path(__file__).resolve().parent
    checked=run_path(str(folder/"stripe_720_deep19.py"))
    read=checked["read"]
    receipt=read("deep-19-all-cells-density.json")
    base=checked["z"]
    rows=checked["rows"][:]
    phase_primes=[p for packet,_,_ in checked["packets"] for p,_,_ in checked["decoded"](packet.name)[0]]
    assert len(phase_primes)==len(checked["used"])==receipt["fresh_primes"]==2225
    for p,phase in zip(phase_primes,checked["rays"][-len(phase_primes):],strict=True):
        rows.append(global_row(p,phase,checked["period"],base["source"],checked["factors"]))
    tree=read("stripe-720-tree-density.json")
    pencils=read("stripe-720-conditional-pencils.json")
    missing=Fraction(0)
    for row,cap,pencil in zip(tree["cases"],receipt["per_cell"],pencils["survival_ceiling_numerators"],strict=True):
        assert row["anchor"]==cap["anchor"]
        if row["anchor"]==[1131,720]:
            assert checked["closed"]==set(range(43))
            upper=Fraction(0)
        else:
            tree_cap=tree_upper(image(rows,row["source"]),row["tree"],checked["factors"])
            assert str(tree_cap)==cap["tree_upper"]
            upper=min(tree_cap,Fraction(*map(int,row["upper"])))
        assert str(upper)==cap["upper"]
        _,_,B,_,D=row["source"]
        weight=Fraction(1,(B*D//4320**2)*4320*6)
        missing+=weight*upper*Fraction(int(pencil),int(pencils["survival_ceiling_denominator"]))
    assert str(missing)==receipt["global_missing_upper"]
    assert str(1-missing)==receipt["global_coverage_lower"]
    print("Rigorous lower bound on covered 720-stripe density:",1-missing)
    print("Rigorous upper bound on unfilled 720-stripe density:",missing)


if __name__ == "__main__":
    main()
