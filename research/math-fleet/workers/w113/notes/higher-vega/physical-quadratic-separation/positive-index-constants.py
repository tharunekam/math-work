"""Print exact integer parameters for the full positive higher-Vega upper interval."""
from math import comb
from sys import argv


def parameters(index):
    if index < 3:
        raise ValueError("The index must be at least three.")
    k = 3*index + 7
    n = k-2
    constraints = comb(k,k//2) + k*comb(k-1,(k-1)//2) + k + 9*index+3
    coefficient = max(400*comb(k,2)+4, 11, 2*n+2*constraints)
    return dict(index=index, sites=k, variables=n, constraints=constraints,
                constant=coefficient, denominator=2**(5+(n+1)//2)*coefficient,
                exponent=n*4**n)


if __name__ == '__main__':
    for d in map(int,argv[1:] or [3,4,8]):
        print(parameters(d))
