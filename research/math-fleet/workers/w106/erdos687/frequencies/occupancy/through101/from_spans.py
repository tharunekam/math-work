"""Recover diagonal occupancy histograms from normalized subset counts."""

import csv
import sys
from collections import defaultdict
from math import comb, isqrt, prod
from pathlib import Path


def primes_up_to(limit):
    return [n for n in range(2, limit + 1)
            if all(n % d for d in range(2, isqrt(n) + 1))]


PRIMES = primes_up_to(101)
INSERTIONS = [p for p in PRIMES if 67 <= p <= 101]


def load_spans(stream):
    spans = defaultdict(list)
    for row in csv.DictReader(stream):
        size, diameter, ways = map(int, (row["size"], row["diameter"], row["small_wheel_phases"]))
        spans[size].append((diameter, ways))
    return spans


def binomial_totals(x, spans):
    period = prod(p for p in PRIMES if p <= x)
    moments = [period]
    for j in range(1, max(spans) + 1):
        translated = sum((x - d) * ways for d, ways in spans[j] if d < x)
        moments.append(translated * prod(p - j for p in PRIMES if 47 < p <= x))
    return moments


def invert(moments):
    counts = [0] * len(moments)
    for k in reversed(range(len(moments))):
        counts[k] = moments[k] - sum(comb(j, k) * counts[j]
                                      for j in range(k + 1, len(counts)))
    assert min(counts) >= 0 and sum(counts) == moments[0]
    return counts


def original_histograms(path):
    values = defaultdict(dict)
    with path.open(newline="") as stream:
        for row in csv.DictReader(stream):
            x, k, count = map(int, (row["cutoff"], row["units"], row["starts"]))
            values[x][k] = count
    return values


def reproduce(spans, original):
    histograms = {}
    for x in range(47, 102):
        moments = binomial_totals(x, spans)
        histogram = invert(moments)
        assert sum(k * n for k, n in enumerate(histogram)) == x * prod(p - 1 for p in PRIMES if p <= x)
        if x <= 66:
            assert {k: n for k, n in enumerate(histogram) if n} == original[x]
        histograms[x] = histogram
    return histograms


def prime_steps(histograms, spans):
    for p in INSERTIONS:
        old, new = histograms[p - 1], histograms[p]
        changes = [b - p * a for a, b in zip(old, new)]
        hinges = [sum((k - t) * changes[k] for k in range(t + 1, len(changes)))
                  for t in range(len(changes))]
        moments = [sum(comb(k, j) * changes[k] for k in range(j, len(changes)))
                   for j in range(len(changes))]
        for j in range(1, len(moments)):
            span_sum = sum((j * d - (j - 1) * p) * ways
                           for d, ways in spans[j] if d < p)
            assert moments[j] == span_sum * prod(q - j for q in PRIMES if 47 < q < p)
        assert moments[:2] == [0, 0] and hinges[0] == 0
        yield p, old, new, hinges, moments


def main():
    if len(sys.argv) != 3 or sys.argv[2] not in {"histograms", "steps"}:
        raise SystemExit("usage: python3 from_spans.py ORIGINAL_CSV histograms|steps < spans.csv")
    spans = load_spans(sys.stdin)
    histograms = reproduce(spans, original_histograms(Path(sys.argv[1])))
    writer = csv.writer(sys.stdout, lineterminator="\n")
    if sys.argv[2] == "histograms":
        writer.writerow(("cutoff", "units", "starts"))
        for x, bins in histograms.items():
            if x >= 67:
                writer.writerows((x, k, n) for k, n in enumerate(bins) if n)
    else:
        writer.writerow(("prime", "threshold", "scaled_hinge", "scaled_binomial_moment"))
        for p, old, new, hinges, moments in prime_steps(histograms, spans):
            last = max(i for i in range(len(old)) if old[i] or new[i])
            assert all(hinges[t] > 0 for t in range(1, last))
            assert all(v == 0 for v in hinges[last:])
            writer.writerows((p, t, hinges[t], moments[t]) for t in range(last + 1))


if __name__ == "__main__":
    main()
