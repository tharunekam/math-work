"""Enumerate rational additional poles through six given integral coordinates."""
import argparse
import json
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod
from sympy import factorint

@lru_cache(None)
def factorization(n):
    return {int(p): int(e) for p,e in factorint(n).items()}

def divisors_from(exps):
    result=[1]
    for p,e in exps.items():
        if e<=0: continue
        old=list(result)
        power=1
        for _ in range(e):
            power*=p
            result.extend(x*power for x in old)
    return result

def anchors(values):
    n=len(values)
    score=lambda a,b:prod(2*e+1 for e in factorization(b-a).values())
    pairs=sorted((score(a,b),a,b) for a,b in combinations(values,2))
    used=set()
    selected=[]
    for _,a,b in pairs:
        if a in used or b in used: continue
        selected.append((a,b));used.update([a,b])
        if len(selected)==n-5: break
    assert len(selected)==n-5
    return selected

def scan(record,bound):
    values=sorted(map(int,record["n"])); selected=anchors(values)
    abc=list(map(int,record["abc"]))
    fixed_roots={-a*b for a,b in combinations(abc,2)}
    found={};tested=0
    for a,b in selected:
        other=[v for v in values if v not in (a,b)]
        diff=b-a; expr=factorization(diff)
        for d in divisors_from({q:1 for q in expr}):
            for k in range(1,bound+1):
                if gcd(d,k)!=1: continue
                exps={p:e-(d%p==0) for p,e in expr.items()}
                for p,e in factorization(k).items(): exps[p]=exps.get(p,0)+e
                gap=k*diff//d
                for u in divisors_from(exps):
                    v=gap//u
                    if u>=v or (u-v)%2: continue
                    small=(v-u)//2
                    for sign,h in [(1,k*a-d*small**2),(-1,k*b+d*small**2)]:
                        if gcd(h,k)!=1: continue
                        tested+=1
                        marks=[a,b]
                        for j,x in enumerate(other):
                            if len(marks)+len(other)-j<6: break
                            f=sign*(k*x-h)
                            if f>0 and f%d==0 and isqrt(f//d)**2==f//d: marks.append(x)
                        if len(marks)<6: continue
                        assert all(sign*(k*x-h)==d*isqrt((sign*(k*x-h))//d)**2 for x in marks)
                        entry=dict(p=[h,k],signed_d=sign*d,marks=sorted(marks),is_old=k==1 and h in fixed_roots)
                        found[(h,k,sign*d)]=entry
    for root in fixed_roots: assert (root,1,1) in found
    return dict(abc=abc,denominator_bound=bound,anchors=selected,primitive_tests=tested,poles=sorted(found.values(),key=lambda z:z["p"]))

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("data");ap.add_argument("bound",type=int);args=ap.parse_args()
    for row in json.load(open(args.data)):
        if len(row["n"])>=6: print(json.dumps(scan(row,args.bound)),flush=True)

if __name__=="__main__": main()
