"""Enumerate both signs of the generalized Pell norm via rational convergents."""
from math import isqrt
from sympy import divisors, factorint, sqrt_mod
import middle


def solutions(D, N, limit):
    h = isqrt(D)
    if h*h == D:
        result = set()
        for divisor in divisors(abs(N)):
            for f in (divisor, -divisor):
                e = N//f
                if (e + f)%2 == 0 and (e - f)%(2*h) == 0:
                    y, z = (e + f)//2, (e - f)//(2*h)
                    if y > 0 and 0 < z <= limit:
                        result.add((y, z))
        return result
    result = set()
    if D in (2, 3) and N < 0:
        for z in range(1, min(limit, isqrt(abs(N))) + 1):
            square = D*z*z + N
            if square > 0 and isqrt(square)**2 == square:
                result.add((isqrt(square), z))
    scales = [1]
    for p, e in factorint(abs(N)).items():
        scales = [g*p**i for g in scales for i in range(e//2 + 1)]
    for g in scales:
        m = N//(g*g)
        M = abs(m)
        for s in ([0] if M == 1 else sqrt_mod(D, M, all_roots=True)):
            P, Q = -int(s), M
            penult_p, last_p = 0, 1
            penult_q, last_q = 1, 0
            while True:
                t = (P + h + int(Q < 0))//Q
                p, q = t*last_p + penult_p, t*last_q + penult_q
                if g*q > limit:
                    break
                y = M*p + int(s)*q
                if y > 0 and y*y - D*q*q == m:
                    result.add((g*y, g*q))
                P = t*Q - P
                assert (D - P*P)%Q == 0
                Q = (D - P*P)//Q
                penult_p, last_p = last_p, p
                penult_q, last_q = last_q, q
    return result


if __name__ == '__main__':
    import json, sys
    middle.pell = solutions
    print(json.dumps(middle.run(int(sys.argv[1]), 10**int(sys.argv[2])), indent=2))
