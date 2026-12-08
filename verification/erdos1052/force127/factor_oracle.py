"""Generate the Lean proper-factor witness table for the two force127 certificates.

Usage: python factor_oracle.py W20_CHECKOUT OUTPUT.inc
Requires SymPy. The resulting table merely proposes divisors; the Lean predicate
checks the strict inequalities and the remainder of division on every use.
"""
import argparse
from collections import defaultdict
from functools import cache
from pathlib import Path
import sys

from sympy import factorint, nextprime

parser = argparse.ArgumentParser()
parser.add_argument("checkout", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()
w20 = args.checkout / "research/math-fleet/workers/w20/runs/20261204-erdos1052-force383"
sys.path.insert(0, str(w20 / "mathematics"))
import singleton_half_search as search
import generate_subtrees

observed = {}
original_composite = generate_subtrees.composite


@cache
def record(n):
    answer = original_composite(n)
    observed[n] = answer
    return answer


generate_subtrees.composite = record
stats = search.Stats()


def visit(state):
    numerator, denominator = search.ratio(state)
    if search.singleton_half(state, numerator, denominator):
        return
    children, failure = search.children(state, numerator, denominator, stats)
    if failure:
        raise ValueError(f"{state}: {failure}")
    for _, child in children:
        visit(child)


visit(((3, 3, 3, 3, 31, 47), 20, 191))
visit(((3, 31, 47, 107), 22, 281))
for exponent in set(range(2, 61)) - {2, 3, 5, 7, 13, 17, 19, 31}:
    assert record(2**exponent - 1)


def divides(n, d):
    return 1 < d < n and n % d == 0


short = (3, 5, 7, 11, 13)
witnesses = {
    n: int(min(factorint(n)))
    for n in sorted(observed)
    if observed[n] and not any(divides(n, d) for d in short)
}
bucket_count = int(nextprime(len(witnesses) // 3))
cell_count = int(nextprime(len(witnesses) * 3 // 2))
buckets = defaultdict(list)
for key in witnesses:
    buckets[key % bucket_count].append(key)
seeds = [0] * bucket_count
choices = [0] * cell_count


def address(n, seed):
    return (n % cell_count + (n // cell_count % (cell_count - 1) + 1) * seed) % cell_count


for bucket, keys in sorted(buckets.items(), key=lambda item: (-len(item[1]), item[0])):
    for seed in range(cell_count):
        cells = [address(n, seed) for n in keys]
        if len(set(cells)) != len(cells) or any(choices[cell] for cell in cells):
            continue
        seeds[bucket] = seed
        for n, cell in zip(keys, cells):
            choices[cell] = witnesses[n]
        break
    else:
        raise ValueError(f"No free cells for {keys}")

for n, expected in observed.items():
    candidate = choices[address(n, seeds[n % bucket_count])]
    assert (any(divides(n, d) for d in short) or divides(n, candidate)) == expected


def packed_lean(name, entries):
    width = max(entries).bit_length()
    stride = 32
    words = [
        hex(sum(x << (width * i) for i, x in enumerate(entries[start:start + stride])))
        for start in range(0, len(entries), stride)
    ]

    def lookup(start, end):
        if end == start + 1:
            return words[start]
        middle = (start + end) // 2
        return f"(if blockIndex < {middle} then {lookup(start, middle)} else {lookup(middle, end)})"

    return (
        f"private def {name} (i : ℕ) : ℕ :=\n"
        f"  let blockIndex := i / {stride}\n"
        f"  let word : ℕ := {lookup(0, len(words))}\n"
        f"  (word >>> ({width} * (i % {stride}))) % {2**width}\n\n"
    )


factors = sorted(set(choices))
indices = {factor: i for i, factor in enumerate(factors)}
text = "namespace Force127Oracle\n\n"
text += packed_lean("seedAt", seeds)
text += packed_lean("indexAt", [indices[value] for value in choices])
text += packed_lean("factorAt", factors)
text += f"""private def candidate (n : ℕ) : ℕ :=
  factorAt (indexAt ((n % {cell_count} + (n / {cell_count} % {cell_count-1} + 1) * seedAt (n % {bucket_count})) % {cell_count}))

def isComposite (n : ℕ) : Bool :=
  ([3, 5, 7, 11, 13] : List ℕ).any (W20CompositeOracle.properFactor n) ||
    W20CompositeOracle.properFactor n (candidate n)

theorem isComposite_sound {{n : ℕ}} (h : isComposite n = true) : ¬ n.Prime := by
  have disj : ([3, 5, 7, 11, 13] : List ℕ).any (W20CompositeOracle.properFactor n) = true ∨
      W20CompositeOracle.properFactor n (candidate n) = true := by
    simpa only [isComposite, Bool.or_eq_true] using h
  rcases disj with left | right
  · obtain ⟨d, _, hd⟩ := List.any_eq_true.mp left
    exact W20CompositeOracle.properFactor_sound hd
  · exact W20CompositeOracle.properFactor_sound right

end Force127Oracle
"""
args.output.write_text(text)
print(f"{len(observed)} screens checked, {len(witnesses)} extra proper divisors")
