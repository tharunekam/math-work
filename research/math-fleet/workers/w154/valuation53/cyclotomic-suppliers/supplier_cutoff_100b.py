"""Construct proper factors for every surviving power below the two cutoff inequalities."""
from math import isqrt
from pathlib import Path

T = 10**11
PERIOD = 161280


def primes_through(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[0:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            first = p*p
            flags[first::p] = bytes((limit-first)//p + 1)
    return [i for i, f in enumerate(flags) if f]


def prime_triples(primes):
    # The three columns are q=Mi−1, 2q+1=2Mi−1, 2q+3=2Mi+1.
    maximum = T//PERIOD
    possible = bytearray([1]) * (maximum + 1)
    possible[0] = 0
    for p in primes:
        if p*p > 2*T+3:
            break
        if PERIOD % p == 0:
            continue
        for c, shift in ((PERIOD, -1), (2*PERIOD, -1), (2*PERIOD, 1)):
            first = (-shift * pow(c, -1, p)) % p
            if c*first+shift <= p:
                first += p
            if first <= maximum:
                possible[first::p] = bytes((maximum-first)//p+1)
    return [(PERIOD*i-1, 1) for i in range(1,maximum+1) if possible[i]]


def main():
    primes = primes_through(isqrt(2*T+3) + 1)
    keys = prime_triples(primes)
    for q in primes:
        if q*q >= T:
            break
        if q%30 != 29 or q%512 != 511:
            continue
        s, k = q**3, 3
        while s*q < T*T:
            if s%PERIOD == PERIOD-1:
                keys.append((q,k))
            k += 2
            s *= q*q
    keys.sort()
    # Forms 1,2 are 2X−1 and 4X−3. Forms 3 through 30 are the compulsory long chain.
    # Codes -1 and -3 give a proper factor of 2s+1 or 2s+3.
    rows = []
    maximum_factor = 0
    for q,k in keys:
        s = q**k
        for p in primes:
            if p <= 2:
                continue
            if (2*s+1)%p == 0 and p<2*s+1:
                form = -1
            elif (2*s+3)%p == 0 and p<2*s+3:
                form = -3
            else:
                x = pow(4,s,p)
                if (2*x-1)%p == 0:
                    form = 1
                elif (4*x-3)%p == 0:
                    form = 2
                else:
                    remainder = (2*(4*x-1))%p
                    for form in range(3,31):
                        if remainder==p-1:
                            break
                        remainder = 2*remainder%p
                    else:
                        continue
            rows.append(f"{q}\t{k}\t{form}\t{p}\n")
            maximum_factor = max(maximum_factor, p)
            break
        else:
            raise ValueError(f"no witness at q={q}, k={k}")
    output = Path(__file__).with_name("hundred-billion-factors.tsv")
    output.write_text("q\tk\tform\tdivisor\n" + "".join(rows))
    print(f"{len(keys)} total keys; {sum(k==1 for _,k in keys)} prime triples; largest factor {maximum_factor}")


if __name__ == "__main__":
    main()
