"""Search all labeled prefix lifetime pairs at m=5,k=4 for the reported sign failure."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial


def mixed_derivative(m, first, second, power=7):
    """kappa(X,Y,...,Y), X=min(E_p,T_p+...+T_i) with analogous Y."""
    horizon_count = max(first[1], second[1])
    labels = sorted({first[0], second[0]})
    birth = {label: 1 << index for index, label in enumerate(labels)}
    done = tuple(tuple(Q(int(a == 0 and b == 0)) for b in range(power+1)) for a in range(2))

    @lru_cache(None)
    def solve(stage, mask):
        if stage > horizon_count:
            return done
        rates = tuple(int(stage <= last and bool(mask & birth[label])) for label, last in (first, second))
        horizon = m-stage
        event_rate = horizon+mask.bit_count()
        onward = solve(stage+1,mask | birth.get(stage+1,0))
        after_deaths = [solve(stage,mask ^ flag) for flag in birth.values() if mask & flag]
        co = [[Q(0)]*(power+1) for _ in range(2)]
        for a in range(2):
            for b in range(power+1):
                val = horizon*onward[a][b]+sum(row[a][b] for row in after_deaths)
                if a:
                    val += rates[0]*co[a-1][b]
                if b:
                    val += rates[1]*co[a][b-1]
                co[a][b] = val/event_rate
        return co

    series = solve(1,birth.get(1,0))
    log_derivative = []
    for p in range(power+1):
        log_derivative.append(series[1][p]-sum(series[0][j]*log_derivative[p-j] for j in range(1,p+1)))
    return factorial(power)*log_derivative[power]


if __name__ == '__main__':
    wanted = Q(-74740799,6480000000)
    pairs = [(p,i) for i in range(1,5) for p in range(1,i+1)]
    negatives = 0
    matches = []
    for X,Y in product(pairs,repeat=2):
        value=mixed_derivative(5,X,Y)
        if value<0:
            negatives+=1
        if value==wanted:
            matches.append((X,Y))
            print(f"X = lifetime born at {X[0]} through {X[1]}, Y = lifetime born at {Y[0]} through {Y[1]}")
            print(f"kappa(X,Y^7) = {value}")
    print(f"Negative cumulants among {len(pairs)**2} ordered pairs: {negatives}")
    assert matches
