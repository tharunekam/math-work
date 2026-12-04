"""Use the proven constant-term obstruction before enumerating quadratic indices."""
import json
import sys
from collections import Counter
from math import isqrt
from inverse_polynomial import inspect


def has_square_constant(c):
    target = c*(c+1)//2
    units = [(d,9-8*d) for d in range(10)]
    for j, symbol in enumerate(str(target)[::-1]):
        q = int(symbol)
        if not q:
            continue
        weight = 80*10**j
        units = [(following, value + weight*(previous-following))
                 for previous,value in units for following in (previous-q,previous+q)
                 if 0<=following<=9]
    return any(value>0 and isqrt(value)**2==value for _,value in units)


def main():
    bound, max_constant = map(int, sys.argv[1:])
    seeds = [c for c in range(max_constant+1) if has_square_constant(c)]
    stats = Counter()
    hits = []
    for c in seeds:
        for a in range(1,bound+1):
            for b in range(1,bound+1):
                inspect({0:c,1:b,2:a},stats,hits)
    print(json.dumps({"max_a_b":bound,"max_c":max_constant,
                      "total_indices":bound**2*(max_constant+1),"viable_constants":seeds,
                      "stats":dict(stats),"hits":hits},indent=2))

if __name__ == "__main__":
    main()
