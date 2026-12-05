"""Exact fixed-prime optimum and second-best one-component count in H10 and H15."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from math import gcd, isqrt
from pathlib import Path


CASES = {
    "H10": (1039, 3, 580355, 440450, "832fd9e44b15898788c8d04000a713ca61f97bc3fc66fbeef98c45757fb25aed"),
    "H15": (33287, 5, 260369759, 561517773, "2820827e4b091f880ec9cfbd64791cc1f53ac7c591780bd41df99107536a47c8"),
}


def score(path, case):
    p,g,multiplier,rotation,digest=CASES[case]
    raw=Path(path).read_bytes()
    assert sha256(raw).hexdigest()==digest
    marks=json.loads(raw)["marks"]
    assert sorted(set(marks))==marks
    assert p>2 and all(p%i for i in range(2,isqrt(p)+1))
    n=p-1
    inv=pow(multiplier,-1,p*n)
    log={pow(g,i,p):i for i in range(n)}
    assert len(log)==n
    # Over exponent column j=x mod n, y=x mod p is A*g^(u*j)+b.
    b=(-rotation)%p
    u=inv%n
    c=log[(multiplier*pow(g,inv*rotation,p))%p]
    assert gcd(u,n)==1
    regular=[x for x in marks if (x-b)%p==pow(g,(u*(x%n)+c)%n,p)]
    direct=[x for x in marks if inv*(x+rotation)%p==pow(g,inv*(x+rotation),p)]
    assert regular==direct
    baseline={x%n for x in regular}
    regular_set=set(regular)
    other=[x for x in marks if x not in regular_set]
    other_cols={x%n for x in other}
    trinomial_bound=(1+isqrt(1+4*(p-2)))//2
    # For a different vertical shift, the ratio of two coincidences fixes both
    # output monomials, so there are at most trinomial_bound coincidences.
    other_shift_upper=trinomial_bound+len(other_cols)
    units=[v for v in range(1,n) if gcd(v,n)==1 and v!=u]
    agreements={v:gcd(abs(v-u),n) for v in units}
    largest=max(agreements.values())
    leaders=[v for v in units if agreements[v]==largest]
    other_exponents=max((agreements[v] for v in units if v not in leaders),default=0)
    other_slope_upper=other_exponents+len(other_cols)
    # For fixed b, two distinct CRT images of j cannot have the same intercept.
    residues={(x%n,log[(x-b)%p]) for x in marks if (x-b)%p}
    best=0
    winning=[]
    details=[]
    for v in leaders:
        hist=Counter((y-v*j)%n for j,y in residues)
        count=max(hist.values())
        details.append([v,count])
        if count>=best:
            if count>best:
                winning=[]
            winning.extend([v,i] for i,k in sorted(hist.items()) if k==count)
            best=count
    assert max(other_shift_upper,other_slope_upper,len(other_cols))<best<len(baseline)
    # A direct evaluation at the integer marks checks every reported runner-up.
    for v,i in winning:
        assert len({x%n for x in marks if (x-b)%p==pow(g,(v*(x%n)+i)%n,p)})==best
    return {"p":p,"g":g,"base_exponent":u,"vertical_shift":b,"intercept_log":c,
            "input_count":len(marks),"sha256":digest,"on_graph_integer_points":len(regular),
            "off_graph_integer_points":len(other),"off_graph_columns":len(other_cols),
            "original_score":len(baseline),"minimum_exceptions":len(marks)-len(baseline),
            "different_shift_upper":other_shift_upper,"other_exponents_upper":other_slope_upper,
            "tested_exponents_and_scores":details,"runner_up_score":best,"runner_up_parameters":winning,
            "guaranteed_unchanged_optimal_graph_under_substitutions":(len(baseline)-best-1)//2}


def small_control():
    """Exhaustively check the two agreement bounds for all affine monomials at p=5,7,11."""
    checked=0
    for p in (5,7,11):
        n=p-1
        units=[v for v in range(1,n) if gcd(v,n)==1]
        graphs={(v,a,b):tuple((a*pow(x,v,p)+b)%p for x in range(1,p))
                for v in units for a in range(1,p) for b in range(p)}
        for (v,a,b),(w,c,d) in combinations(graphs,2):
            hits=sum(x==y for x,y in zip(graphs[v,a,b],graphs[w,c,d]))
            if b!=d:
                assert hits*(hits-1)<=p-2
            elif v!=w:
                assert hits<=gcd(abs(v-w),n)
            else:
                assert hits==0
            checked+=1
    return checked


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("H10")
    cli.add_argument("H15")
    args=vars(cli.parse_args())
    result={name:score(path,name) for name,path in args.items()}
    result["exhaustive_small_pairs"]=small_control()
    print(json.dumps(result,indent=2,sort_keys=True))
