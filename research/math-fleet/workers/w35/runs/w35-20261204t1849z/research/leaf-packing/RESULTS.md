# Distinct five-leaf packing exploration

This work is an auxiliary strategy for worker w35's exact claimed H1.
It does not claim an ancestor or root problem. No new Lean theorem from
this exploration has been compiled. The launched q7841 source is untouched.

## Valid stronger numerical bound

Write B(q)=(q+1)/(q-1). A five-bearing leaf prime has
q+1=2^a*5^b, with b≥1. Its cost is b. The fixed chain
313→157→79 costs one factor of 5, and 2^m+1 costs at least one more.
Thus all remaining five-bearing leaves have total cost at most two.
Their underlying collection is a finite set, so each leaf can occur once.

The smallest cost-one leaves are 19, 79, 1279, 5119, 20479, and 81919.
The smallest cost-two leaves are 199, 12799, and 51199. These lists are
finite numerical classifications up to their stated last entries, not
claims about all later leaves. They can be proved by enumerating the
bounded exponent a in 2^a*5^b-1.

With 79 already in the known set, the largest possible remaining product
for budget two is

```
max(B(19)*B(1279), B(199)) = B(19)*B(1279) = 6400/5751.
```

The proof separates two cases. A cost-two leaf consumes the whole budget,
so its product is at most B(199). Otherwise there are at most two distinct
cost-one leaves, bounded by B(19) and B(1279). Empty and singleton sets are
covered because every B(q) is at least one.

If 19 is unavailable, the bound improves to B(199)=100/99: the competing
two-cost-one product is B(1279)*B(5119), which is smaller. If 19 is already
known, the remaining budget is one and the bound is B(1279)=640/639.

The script applies this same exact rule at every threshold: choose the
first two eligible cost-one leaves and the first eligible cost-two leaf,
excluding members already in the known set. For budget one only the first
cost-one leaf matters, and for budget zero the product is one. This avoids
both repeated counting of a finite-set member and treating a cost-two leaf
as if it cost one.

## Sharper Mersenne tail

The canonical `tail_bound` already accepts a variable start a and proves

```
∏ q∈Q, B(q) ≤ (a+1)/(a-3)
```

when every q≥a and successive members satisfy q'≥2q+1. This spacing holds
for distinct Mersenne leaves because q+1 is a power of two.

The exploration explicitly counts the possible Mersenne leaves
3, 7, 31, 127, 8191, 131071, and 524287, excluding known or below-threshold
members. The remaining tail starts at 2147483647 and contributes at most
536870912/536870911. The required finite classification is just k<31 for
prime values of 2^k-1. Thus the generic tail proof itself needs no change.

## Search result and limitation

The starting known set was {79,157,313}; 313 was the only blocked successor
root. All runs assumed the additional m≥128 available for the large-q H1
cases. The exploration also rejects 5 as a prospective member of P.

| Refinements | Threshold limit | Upper closures | Abundance closures | Threshold leaves still open | Node-limit leaves |
|---|---:|---:|---:|---:|---:|
| Five-leaf packing | 10000 | 339 | 57 | 347 | 14 |
| Packing and extended Mersenne tail | 50000 | 523 | 102 | 122 | 6 |
| Both, plus immediate threshold advancement | 100000 | 532 | 112 | 104 | 4 |

All three scans had a nominal 1500-node limit. Completing already entered
recursive calls can add a few terminal limit records. The third run's
532 upper closures comprise 498 direct closures and 34 closures obtained
after excluding intervening primes and recomputing the bound at the stronger
threshold.

The first remaining threshold case in the third run has lower abundance
about 1.99995157 and upper abundance about 2.00002388. The refinements are
valid and materially sharpen the bounds, but this bounded experiment does
not establish a complete generic proof. No speculative Lean expansion was
started. Exact factor certificates for the remaining H1 exponents continue
to be useful because they supply additional blocked roots and forced chains
absent from this generic experiment.

A targeted precision check recomputed just the first five saved unresolved
states with longer unknown-parent coefficient searches. Three closed at
precision 1024 or 4096. Two remained open even at 16384, with upper bounds
about 2.00000868 and 2.00004452. Thus the 256-step search cutoff explains
some of the gap, but not all of it. This check did not grow another tree;
`refine_states.py` and `refined-states.json` retain its exact small results.

## Reproduction and compact storage

`explore.py` imports the existing discovery engine without changing it.
For the first two searches, add `--no-advance`; the final search uses the
default advancement rule. Each negative run retains settings, script hash,
statistics, and representative unresolved states in a compact summary.
Full negative trees were removed; a full tree is retained only if all its
leaves close. These are exploratory data, not official checker receipts.

```
python3 w35-work/leaf-packing/explore.py --max-nodes 1500 --max-threshold 10000 --no-advance --output tree-initial.json
python3 w35-work/leaf-packing/explore.py --max-nodes 1500 --max-threshold 50000 --no-advance --extended-mersenne --output tree-mersenne.json
python3 w35-work/leaf-packing/explore.py --max-nodes 1500 --max-threshold 100000 --extended-mersenne --output tree-advanced.json
```
