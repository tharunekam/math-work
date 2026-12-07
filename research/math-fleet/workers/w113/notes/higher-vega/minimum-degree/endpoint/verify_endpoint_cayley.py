"""Literal Cayley graph and exact physical checks for the 6k endpoint family."""
from fractions import Fraction as F
from itertools import product
import json


def edge(k,v,w):
    gap=(w-v)%(6*k)
    return k<=gap<2*k or 4*k<gap<=5*k


def selector(parts):
    k=len(parts)
    weights=[p/(6*sum(parts)) for p in parts]
    mass=[6*w for w in weights]
    heavy=max(range(k),key=lambda r:mass[r])
    # Rotation is an actual Cayley translation.
    if heavy:
        moved=selector(parts[heavy:]+parts[:heavy])
        return [moved[(j-heavy)%(6*k)] for j in range(6*k)]
    p=mass[0]
    if k==1:
        return [weights[0] if j%2==0 else F(0) for j in range(6)]
    first=[F(0)]*(6*k)
    for r,w in enumerate(weights):
        first[r]=first[3*k+r]=w
    remaining=F(1,6)
    for r,w in enumerate(weights):
        y=min(remaining,2*w);remaining-=y
        first[k+r]=first[4*k+r]=y/2
    second=[F(0)]*(6*k)
    for block in (0,2,4):second[block*k]=weights[0]
    rest=selector(parts[1:])
    for block in range(6):
        for r in range(1,k):
            second[block*k+r]=(1-p)*rest[block*(k-1)+r-1]
    def cost(x):
        return sum(x[a]*x[b] for a in range(6*k) for b in range(a+1,6*k) if edge(k,a,b))
    return min((first,second),key=cost)


def main():
    checks=0;worst=F(0)
    for k in range(1,7):
        for parts in product(range(1,4),repeat=k):
            total=sum(parts);w=[F(parts[v%k],6*total) for v in range(6*k)]
            y=selector([F(p) for p in parts])
            assert len(y)==6*k and sum(y)==F(1,2) and all(0<=a<=b for a,b in zip(y,w))
            assert all(sum(w[b] for b in range(6*k) if edge(k,a,b))==F(1,3) for a in range(6*k))
            v=sum(y[a]*y[b] for a in range(6*k) for b in range(a+1,6*k) if edge(k,a,b))
            delta=5-72*v
            assert delta>=0 and delta*delta>=13
            worst=max(worst,v);checks+=1
    print(json.dumps(dict(original_rational_weightings=checks,max_observed=str(worst),
                          verified_uniform_upper="(5-sqrt(13))/72"),sort_keys=True))


if __name__=='__main__':
    main()
