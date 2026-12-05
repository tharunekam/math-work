"""Build the unsigned-integer grid kernel and certify its finite probability bounds."""
import json
import math
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

def cutoff(k, numerator, denominator):
    low, high = 1, 1 << ((numerator*k + denominator-1) // denominator)
    while low < high:
        middle = (low + high + 1) // 2
        if middle**denominator <= 1 << (numerator*k):
            low = middle
        else:
            high = middle - 1
    return low

def tail_mass(primes, cap):
    coefficients = [1] + [0] * cap
    for p in primes:
        for j in range(cap, 0, -1):
            coefficients[j] = (p-1)*coefficients[j] + coefficients[j-1]
        coefficients[0] *= p-1
    return 1 - Fraction(sum(coefficients), math.prod(primes))

def main():
    bits, first, last, numerator, denominator = map(int, sys.argv[1:])
    if not 0 < numerator < denominator:
        raise ValueError('The cutoff exponent must be strictly between zero and one.')
    here = Path(__file__).resolve().parent
    binary = here / "window-enclosure"
    subprocess.run(["c++", "-O3", "-std=c++17", str(here/"window-enclosure.cpp"),
                    "-o", str(binary)], check=True)
    cutoffs = [cutoff(k, numerator, denominator) for k in range(first,last+1)]
    primes = [p for p in range(2,cutoffs[-1]+1)
              if all(p % i for i in range(2,math.isqrt(p)+1))]
    with subprocess.Popen([str(binary), str(bits), str(first), str(last)],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as child:
        child.stdin.write("".join(f"{p}\n" for p in cutoffs))
        child.stdin.close()
        for k, p in zip(range(first,last+1), cutoffs):
            line = child.stdout.readline()
            if not line:
                raise RuntimeError(f"grid stopped before scale {k} with status {child.wait()}")
            emit_bounds(k, p, json.loads(line), numerator, denominator, primes)
        if child.stdout.read().strip() or child.wait():
            raise RuntimeError("unexpected grid output or exit status")

def emit_bounds(k, p, row, numerator, denominator, primes):
    assert (k, p) == (row["k"], row["P"])
    used = [q for q in primes if q <= p]
    assert len(used) == row["prime_count"]
    tail = tail_mass(used, row["K"])
    variation = Fraction(len(used)*(row["N"]+1), row["M"])
    tail = Fraction(-(-tail.numerator * (1 << 80) // tail.denominator), 1 << 80)
    row["power"] = [numerator, denominator]
    row["tail_upper"] = str(tail)
    row["tv_error"] = str(variation)
    bounds = {}
    for centre, sides in row["grid_masses"].items():
        bounds[centre] = []
        for inner, outer in sides:
            assert 0 <= inner <= outer <= row["M"]
            low = max(0,Fraction(inner,row["M"])-tail-variation)
            high = min(1,Fraction(outer,row["M"])+tail+variation)
            bounds[centre].append([str(v*(1 << k)) for v in (low,high)])
    row["bounds_for_mass_over_h"] = bounds
    print(json.dumps(row),flush=True)

if __name__ == "__main__":
    main()
