"""Verify the 10,000 largest nine-digit prefixes by exact divisor events.

Run beside certify_prefixes.py and decode_exceptions.py, with the packed nine-digit
prefix table in the same directory. Only the strongest d=5 threshold is used in
this terminal band. Every decision is independently compared to the archived list.
"""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

from certify_prefixes import decimal_product, head, integer_caps


def sweep(first, last, cutoff):
    anchor = head(first, cutoff)
    changes = [0] * (last - first + 1)
    events = 0
    for q in range(1, cutoff):
        multiple = (first // q + 1) * q
        for value in range(multiple, last + 1, q):
            quotient = value // q
            changes[value - first] += decimal_product(quotient) - decimal_product(quotient - 1)
            events += 1
    totals = []
    value = anchor
    for difference in changes:
        value += difference
        totals.append(value)
    return totals, events


def main():
    first, last, cutoff = 999990000, 999999999, 100000
    cap = integer_caps(9, 5)[99][5]
    totals, events = sweep(first, last, cutoff)
    exceptions = [first + offset for offset, value in enumerate(totals) if cap < value]
    decoded = subprocess.check_output([sys.executable, Path(__file__).with_name("decode_exceptions.py")])
    archived = [int(line) for line in decoded.splitlines() if first <= int(line) <= last]
    assert exceptions == archived
    assert totals[0] == head(first, cutoff) and totals[-1] == head(last, cutoff)
    for offset in (1, 37, 111, 999, 4103, 8192):
        assert totals[offset] == head(first + offset, cutoff)
    raw = "".join(f"{x}\n" for x in exceptions).encode()
    print(f"prefixes={len(totals)} cap={cap} events={events} excluded={len(exceptions)}")
    print(f"first_sum={totals[0]} final_sum={totals[-1]} exceptions_sha256={sha256(raw).hexdigest()}")


if __name__ == "__main__":
    main()
