"""Replay the complete reduced-residue cycles for the exact finite forcing formula."""
import json
from math import prod
from pathlib import Path


def maximal_gap(primes):
    modulus = prod(primes)
    if modulus == 1:
        return (1, 0)
    blocked = bytearray(modulus)
    for prime in primes:
        blocked[::prime] = b"\1" * ((modulus - 1) // prime + 1)
    units = (i for i in range(modulus) if not blocked[i])
    first = prev = next(units)
    maximum, start = (0, first)
    for current in units:
        if current - prev > maximum:
            maximum, start = current - prev, prev
        prev = current
    if first + modulus - prev > maximum:
        return (first + modulus - prev, prev)
    return (maximum, start)


def main():
    data = json.loads(Path(__file__).with_name("forcing-small.json").read_text())
    primes = []
    for row in data:
        primes.append(row["u"])
        assert prod(primes) == row["primorial"]
        assert max(i["forcing"] for i in row["omit_one_prime"]) == row["forcing_width"]
        for term in row["omit_one_prime"]:
            p = term["p"]
            j, start = maximal_gap([q for q in primes if q != p])
            assert (j, start, p*j) == (term["j"], term["left"], term["forcing"])
        print(row["u"], row["forcing_width"])


if __name__ == "__main__":
    main()
