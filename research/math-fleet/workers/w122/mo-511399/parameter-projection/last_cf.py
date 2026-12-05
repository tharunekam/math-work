"""Project all integral marks at which the last polynomial factor is a square."""
import json
import sys
from math import isqrt
from exact import abc, marks
from middle_cf import solutions


def run(max_x, max_k):
    raw, pairs, recovered, direct = ([0, 0] for _ in range(4))
    extras = [[], []]
    for x in range(1, max_x + 1):
        for family in (1, 2):
            index = family - 1
            rhs = (x + 1)*(2*x + 1 if family == 1 else 4 - 5*x)
            bound = max_k if family == 1 else 2*max_k**2 - 3
            rows = solutions(x*(x + 1), rhs, bound)
            raw[index] += len(rows)
            low = set()
            for y, z in rows:
                k = z
                if family == 2:
                    k = isqrt((z + 3)//2)
                    if y%2 or 2*k*k - 3 != z:
                        continue
                if not 3 <= k <= max_k:
                    continue
                if k <= 150:
                    low.add(k)
                _, b, c = abc(family, k)
                root = y if family == 1 else y//2
                assert root**2 == (x + 1)*(b*x + 1)
                pairs[index] += 1
                value = c*x + 1
                r = isqrt(value)
                if r*r == value:
                    if x in marks(family, k):
                        recovered[index] += 1
                    else:
                        extras[index].append((k, x, root*r))
            if x <= 512:
                oracle = {k for k in range(3, 151) if (lambda q: isqrt(q)**2 == q)((1+x)*(1+x*abc(family, k)[1]))}
                assert oracle == low, (family, x, oracle^low)
                direct[index] += len(oracle)
    return dict(maximum_input=max_x, maximum_parameter=str(max_k), pell_solutions=raw,
                first_two_factors_square=pairs, recovered_known_marks=recovered,
                direct_oracle_recovered=direct, extra=extras)


if __name__ == '__main__':
    print(json.dumps(run(int(sys.argv[1]), 10**int(sys.argv[2])), indent=2))
