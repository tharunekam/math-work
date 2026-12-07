"""Exact complement and shared-prefix calculations in the shell-uniqueness proof."""
from fractions import Fraction
from itertools import combinations
import json


def elementary(marks):
    row=[Fraction(1)]
    for e in marks:
        t=Fraction(1,1<<e)
        row.append(Fraction())
        for i in range(len(row)-1,0,-1):
            row[i]+=t*row[i-1]
    return row


def complement(p, coefficients, skip=0):
    total=Fraction()
    den=1
    for i in range(skip):
        den*=p-i
    for i,value in enumerate(coefficients):
        if i:
            den*=p-skip-i+1
        total+=value/den
    return total


def test():
    add=0
    first=0
    order=0
    for j in (3,5,9,13,20):
        for start in (1,3,8):
            low=list(range(start,start+2*j,2))
            base=elementary(low)
            u=sum(Fraction(1,1<<e) for e in low)
            for a in range(1,6):
                p=j+a
                for l in (1,2,3,5,8):
                    assert complement(p,base)-complement(p+l,base)>=u*l/(p*(p+l))
                    order+=1
                f=max(low)+12
                for shifts in combinations(range(7),a):
                    high=[f+i for i in shifts]
                    change=complement(p,elementary(low+high))-complement(p,base)
                    uh=sum(Fraction(1,1<<e) for e in high)
                    assert 0<change<=uh*Fraction(p,(p-1)**2)
                    add+=1
            for r in (1,2,3,5):
                f=max(low)+15
                p=j+r+2
                U=[f]+[f+r+3+i for i in range(r-1)]
                V=[f+i for i in range(1,r+1)]
                v=Fraction(1,1<<f)
                gap=sum(Fraction(1,1<<e) for e in U)-sum(Fraction(1,1<<e) for e in V)
                assert gap>=v/(1<<r)
                linear=complement(p,base,skip=1)
                difference=complement(p,elementary(low+U))-complement(p,elementary(low+V))
                assert linear>=Fraction(1,p)
                assert abs(difference-linear*gap)<8*v*v
                assert difference>v/Fraction(p*(1<<(r+1)))
                first+=1
    return dict(ordinary_tail_bounds=add,first_differing_bit_bounds=first,
        factorial_correction_order_comparisons=order,arithmetic="exact rational")


if __name__=="__main__":
    print(json.dumps(test(),indent=2))
