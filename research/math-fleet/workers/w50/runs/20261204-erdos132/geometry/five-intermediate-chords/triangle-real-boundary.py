"""Grade the forty boundary families of the rational triangle circle-seed parametrization."""
import argparse
import json
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
import runpy
from flint import fmpz_poly, fmpq_poly

record_family = runpy.run_path(str(Path(__file__).with_name("triangle-real-pencil.py")))["record_family"]
ONE = fmpz_poly([1])


def squarefree(f):
    if f.degree()<1:
        return ONE
    return f//f.gcd(f.derivative())


@lru_cache(maxsize=None)
def has_real_root(coefficients):
    f=fmpq_poly(list(coefficients))
    if f.degree()==1:
        return True
    sturm=[f,f.derivative()]
    while True:
        nxt=-(sturm[-2]%sturm[-1])
        if not nxt:
            break
        sturm.append(nxt)
    def changes(negative):
        signs=[(g.leading_coefficient()>0) ^ (negative and g.degree()%2==1) for g in sturm]
        return sum(x!=y for x,y in zip(signs,signs[1:]))
    return changes(True)>changes(False)


def boundary_factors(norm,guards,groups):
    if any(not f for f in guards):
        return set(),False
    choices=[g for g in groups if all(g)]
    seeds=[norm] if norm else min(choices,key=len) if choices else []
    if not seeds:
        return set(),True
    factors=set()
    for seed in seeds:
        f=squarefree(seed)
        for guard in guards:
            if f.degree()<1:
                break
            f=f//f.gcd(guard)
        for group in choices:
            if f.degree()<1:
                break
            unmatched=f
            for q in group:
                unmatched=unmatched//unmatched.gcd(q)
                if unmatched.degree()<1:
                    break
            f=f//unmatched
        if f.degree()>=1:
            for t,_ in f.factor()[1]:
                a=tuple(map(int,t))
                if has_real_root(a):
                    factors.add(a)
    return factors,False


def grade_chart(chart,sign):
    wild=[]
    incidence=defaultdict(list)
    for i,data in enumerate(record_family(chart,sign)):
        factors,always=boundary_factors(*data)
        if always:
            wild.append(i)
        for q in factors:
            incidence[q].append(i)
    assert i+1==512
    largest=max([len(wild)]+[len(wild)+len(ids) for ids in incidence.values()])
    eligible=[{"phasePolynomial":q,"ids":wild+ids} for q,ids in incidence.items() if len(wild)+len(ids)>=10]
    return {"chart":chart,"sign":sign,"words":i+1,"wild":wild,"realFactors":len(incidence),
            "largest":largest,"eligible":eligible}


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("first",type=int)
    p.add_argument("end",type=int)
    args=p.parse_args()
    assert 0<=args.first<args.end<=20
    out=[grade_chart(i,sign) for i in range(args.first,args.end) for sign in (-1,1)]
    print(json.dumps(out,separators=(",",":")))
