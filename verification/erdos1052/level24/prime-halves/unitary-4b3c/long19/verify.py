"""Verify all thirty residue cases and compare them with exact cyclotomic values."""
from collections import Counter
from math import isqrt, prod

P = 19
Y = (4, 5, 6, 9, 16, 17)
R = (11, 13, 5, 7, 17)  # prime representatives of 2,4,5,7,8 modulo 9
POW = [pow(10, j, P) for j in range(18)]
LOG = {x:i for i,x in enumerate(POW)}


def divisors(n):
    return sorted({d for i in range(1,isqrt(n)+1) if n%i==0 for d in (i,n//i)})


def phi_at(n, x):
    # Recover each exact cyclotomic integer from X^m-1 = product_{d|m} Phi_d(X).
    factors = {}
    for d in divisors(n):
        proper = prod(value for e,value in factors.items() if d%e==0)
        q, remainder = divmod(x**d-1, proper)
        assert remainder == 0
        factors[d] = q
    return factors[n]


def ratio(y, r):
    return (1+pow(y,r,P))*pow(y+1,-1,P)%P


def row(y, r):
    A = ratio(y,r)
    B = ratio(pow(y,3,P),r)
    c = (A, B*pow(A,-1,P)%P, pow(B,-1,P))
    assert prod(c)%P == 1 and A != 1
    return c, tuple(LOG[v] for v in c)


def main():
    assert len(LOG) == 18 and POW[1] == 10
    hit = {r:next(i for i in range(18) if (r+pow(2,i,P)-1)%P==0) for r in range(P) if r!=1}
    assert [r for r,j in hit.items() if max(0,j-1)>15] == [10]
    layers = [(1+9*pow(10,i,P))%P for i in range(18)]
    assert len(set(layers)) == 18 and layers[:16] == [10,15,8,14,17,9,5,3,2,11,6,13,7,4,12,16]
    assert set(Y)=={x for x in range(P) if pow(x,9,P)==1 and pow(x,3,P)!=1}
    assert {r%9 for r in R}=={2,4,5,7,8}
    distribution=Counter()
    for x in Y:
        A=(1+x)*10%P
        B=(1+pow(x,3,P))*10%P
        normalized=(A, B*pow(A,-1,P)%P, pow(B,-1,P))
        # Choose an odd positive representative to evaluate C1=(X+1)/2 in integers.
        odd_x=x if x%2 else x+P
        exact=( (odd_x+1)//2, phi_at(6,odd_x), phi_at(18,odd_x) )
        assert prod(exact)==(odd_x**9+1)//2 and tuple(v%P for v in exact)==normalized
        if x==4:
            assert normalized==(12,13,5) and tuple(LOG[v] for v in normalized)==(3,13,2)
        costs=[]
        for r in R:
            residues,logs=row(x,r)
            distribution[sum(logs)] += 1
            costs.append(sum(logs))
            for a in (1,2):
                d=r**a
                y=pow(x,r**(a-1),P)
                actual=tuple(phi_at(2*m*d,x) for m in (1,3,9))
                assert prod(actual)==phi_at(2*d,x**9)
                assert tuple(v%P for v in actual)==row(y,r)[0]
        print(x,*costs)
    assert distribution == {18:22,36:8}
    prefixes=(0,36,54,90,126,162,180)
    for x in Y:
        y=x
        cost=0
        for _ in range(6):
            cost+=sum(row(y,5)[1])
            y=pow(y,5,P)
        assert y==x and cost==180
    y=4
    cost=0
    for s in range(128):
        assert cost==180*(s//6)+prefixes[s%6]
        cost+=sum(row(y,5)[1])
        y=pow(y,5,P)
    assert pow(53,2**24,P) == 4 and row(4,5)[1] == (7,17,12)
    assert sum(row(4,5)[1])*16 == 576
    vertices=(18+36)*16
    assert vertices==864 and min(a for a in range(vertices+3,vertices+9) if a%4==2)==870
    print("30 residue pairs; 60 independent exact-integer cyclotomic tests; 22 cost 18, 8 cost 36; 6 normalized triples; 6 block checks; 128 prefix checks")


if __name__ == "__main__":
    main()
