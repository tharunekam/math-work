"""End-to-end checks with known input polynomials and independently computed decimal outputs."""
from inverse_output import solve_coefficients
import json


def evaluate(p,z):
    return sum(a*z**j for j,a in enumerate(p))


def decimal_output(p,k):
    n,r=divmod(evaluate(p,10**k),3)
    assert r==0
    digits=str(n*(n+1)//2)
    return int(''.join(str(abs(int(a)-int(b))) for a,b in zip(digits,digits[1:])) or '0')


def check(p):
    q=10**26
    v=10*decimal_output(p,26)
    B=[]
    while v:
        v,b=divmod(v,q)
        B.append(b)
    for k in (17,31,39):
        assert 10*decimal_output(p,k)==evaluate(B,10**k)
    found=solve_coefficients(B)
    assert list(p) in [list(row['P']) for row in found]
    return dict(input_index_numerator=p,ten_times_output=B,recovered_count=len(found))


if __name__=='__main__':
    samples=[(0,10,0,2),(-1,20,0,2),(1,0,10,0,4),(2,20,0,0,0,2),
             (1,20,0,10,0,0,2),(0,10,0,0,18,0,0,2)]
    print(json.dumps([check(p) for p in samples],indent=2))
