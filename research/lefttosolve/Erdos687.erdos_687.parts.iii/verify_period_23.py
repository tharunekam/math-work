"""Check every starting residue modulo 23 primorial, including cyclic boundary windows."""

from math import prod

primes = (2, 3, 5, 7, 11, 13, 17, 19, 23)
period = prod(primes)
starts = []
width = 1_000_000
for offset in range(0, period, width):
    span = min(width, period - offset)
    units = bytearray([1]) * (span + 39)
    for p in primes:
        first = -offset % p
        units[first::p] = bytes(len(units[first::p]))
    assert units.find(bytes(40)) == -1
    pos = units.find(bytes(39))
    while 0 <= pos < span:
        starts.append(offset + pos)
        pos = units.find(bytes(39), pos + 1)

assert starts
print(f"Period {period}. Starts of runs of length 39: {len(starts)}.")
print(f"First start {starts[0]}. No run of length 40.")
