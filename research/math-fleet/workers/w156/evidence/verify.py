from fractions import Fraction
from math import isqrt, prod

def weight(n):
    return 1 if n == 0 else prod(map(int, str(n)))

def certificate():
    maximum = Fraction()
    winners = []
    nonempty = 0
    empty = 0
    for y in range(10, 100):
        cuts = [10, isqrt(10*y), isqrt(100*y), 100]
        bound = Fraction()
        for c, (lo, hi) in enumerate(zip(cuts, cuts[1:]), start=1):
            if lo == hi:
                empty += 1
                continue
            nonempty += 1
            assert hi**2 <= y*10**c
            start = y*10**(c+1)//hi
            end = ((y+1)*10**(c+1)+lo-1)//lo
            bound += Fraction(sum(map(weight,range(start,end+1))),45**2*9**c)
        if bound > maximum:
            maximum, winners = bound, [y]
        elif bound == maximum:
            winners.append(y)
    assert (maximum,winners,nonempty,empty) == (Fraction(4723,729),[99],267,3)
    assert maximum < Fraction(13,2)
    mass = sum(max(map(weight, range(99//q+1))) for q in range(1,100))
    assert mass == 385
    geometric = lambda d: Fraction(13,2)*Fraction(5,9)**d/(1-Fraction(5,9))
    assert geometric(9) == Fraction(25390625,344373768)
    assert geometric(9) + Fraction(1,1000) < Fraction(81,1000)
    assert geometric(2) == Fraction(325,72)
    assert 1000*100000*9**5 <= 9**18
    assert 3*11 < 4*9
    print("mantissas",nonempty,empty,maximum,winners,"head mass",mass)

if __name__ == "__main__":
    certificate()
