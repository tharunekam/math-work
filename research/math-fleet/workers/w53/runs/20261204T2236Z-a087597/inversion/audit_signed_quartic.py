"""Check signed quartic indices by balanced-radix numeric evaluation and digit inversion."""
from collections import Counter
from itertools import product
import json
import sys
from audit_inverse import inspect


def main():
    w, ec = map(int,sys.argv[1:])
    radix = 10**6
    assert 5*(ec+4*w)*(ec+4*w+1)<radix//2
    counts = Counter()
    tally = Counter()
    for a,b,c,d in product(range(1,w+1),repeat=4):
        leading = (((a*radix+b)*radix-c)*radix+d)*radix
        for e in range(ec+1):
            counts["raw_indices"] += 1
            index = leading+e
            # Balanced base-radix coefficients equal those of 10Q by the size bound.
            y = 5*index*(index+1)
            for _ in range(9):
                y,r = divmod(y,radix)
                if r > radix//2:  # The current true coefficient is negative.
                    break
            else:
                assert y==0
                counts["nonnegative_output"] += 1
                inspect([(4,a),(3,b),(2,-c),(1,d),(0,e)],tally)
    print(json.dumps({"bound":w,"max_constant":ec,"counts":dict(counts),"search":dict(tally),
                      "exact_decimal_top":tally["exact_decimal_top"]},indent=2))


if __name__ == "__main__":
    main()
