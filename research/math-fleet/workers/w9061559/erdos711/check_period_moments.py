"""Independent finite checks for the truncated divisor moment estimate."""
from collections import Counter
from fractions import Fraction
from math import lcm

def check(n, orders):
    period = lcm(*range(1, n+1))
    histogram = Counter(sum(x % d == 0 for d in range(1, n+1))
                        for x in range(period))
    counts = {1: 1}
    harmonic = sum(Fraction(1,d) for d in range(1,n+1))
    for k in range(1, orders+1):
        new = Counter()
        for previous, count in counts.items():
            for d in range(1,n+1):
                new[lcm(previous,d)] += count
        counts = new
        by_tuple = sum(Fraction(count,den) for den,count in counts.items())
        by_shift = Fraction(sum(count*degree**k for degree,count in histogram.items()),period)
        assert by_tuple == by_shift
        assert by_tuple <= harmonic**(2**k-1)
    print(f"n={n} period={period} moments=1..{orders} exact")

if __name__ == "__main__":
    for n in range(1,16):
        check(n,6)
