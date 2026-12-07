# Exact prime matching widths through 59

For n≥2, h(n) is the least W such that in every W consecutive integer slots the primes p≤n can be assigned distinct multiples. Write g(n) for the same quantity using every integer from 1 to n. The corresponding open-interval lengths are h(n)+1 and g(n)+1. Composite cutoffs inherit the preceding prime’s value of h.

| Prime cutoff | Prime rows h, slots | All rows g, slots |
|---:|---:|---:|
| 2 | 2 | 2 |
| 3 | 4 | 4 |
| 5 | 6 | 8 |
| 7 | 10 | 12 |
| 11 | 14 | 20 |
| 13 | 22 | 24 |
| 17 | 26 | 33 |
| 19 | 34 | 39 |
| 23 | 38 | 51 |
| 29 | 46 | 69 |
| 31 | 58 | 75 |
| 37 | 62 | ≥93 |
| 41 | 74 | ≥105 |
| 43 | 82 | ≥111 |
| 47 | 86 | ≥123 |
| 53 | 94 | ≥141 |
| 59 | 111 | ≥159 |

For successive primes p<q one always has h(q)≥2p. A run of 2p−1 integers centered on a multiple of pq offers just the center to both rows. The exact values from q=3 through q=53 attain this lower bound. The first exception occurs at q=59, where the lower bound from two rows is 106 and the exact width is 111 slots.

## The obstruction at 59

Take the 110 integers starting at z=4,263,986,561 and use relative positions y=0,…,109. Direct integer division gives:

| Prime | Relative slots at which p divides z+y |
|---:|---|
| 37 | 36, 73 |
| 41 | 32, 73 |
| 43 | 36, 79 |
| 47 | 32, 79 |
| 53 | 20, 73 |
| 59 | 20, 79 |

Six rows have five neighboring slots, so an injective assignment is impossible. The phase constraints repeat modulo 9,586,934,839, the product of these six primes. The lower certificate requires no assumptions about any of the other primes ≤59.

## Exhaustive upper certification

For width W and a prime p, a residue r specifies the complete set of possible neighbors in relative coordinates:

    C(p,r) = {y : 0≤y<W and y≡r modulo p}.

For a proposed Hall obstruction with s rows, each chosen class and their total union must have at most s−1 members. The Chinese remainder theorem realizes every choice of one phase per selected prime, simultaneously, by a positive interval start z satisfying z≡−r modulo p. Thus enumerating phases is exact. Adding slots never destroys a matching, so a failed W−1 window and an exhaustive positive W check determine h.

The primary JavaScript search fixes s and enumerates all s-row families drawn from primes with floor(W/p)<s. For each family it explores every residue, ending a branch immediately when the union has at least s slots. With W=111 there are 1,289 row families left by the initial filter and 22,888 phase search states. Every family passes Hall’s condition.

The independent Python verifier uses a different recurrence. At each s it processes the prime rows in order, keeping a dictionary from the neighbor bitmask to the largest number of processed rows that can be selected with exactly that mask. It either skips the next prime or appends one of its full phase classes. For equal masks, the larger row count dominates at all later stages because feasibility of future choices depends only on the mask and the remaining primes. Masks of size at least s are discarded. A state also disappears if its count plus all remaining primes is less than s. No state reaches count s. At n=59 and W=111 this verifier expands 5,860 states and holds at most 947 masks in a single layer. Its lower check constructs the CRT integer and uses direct divisibility for every slot.

The tested upper bounds cover every possible interval start at each listed cutoff. The finite stopping point was chosen to include the first departure from the two-largest-primes lower bound. These finite data do not determine an asymptotic exponent or an additional all-row width.

## Replay and comparisons

Run the following in the directory containing these files:

```sh
node phase_search.js > fresh-phase.json
cmp fresh-phase.json phase-boundaries.json
python3 independent_check.py fresh-phase.json > fresh-independent.json
cmp fresh-independent.json independent-receipt.json
```

The all-row comparison through n=19 uses the published computational report’s open-interval values minus one. The n=23,29,31 entries use the fleet’s exhaustive all-row receipts, including checked-through-32.json. At prime cutoffs from n=37 onward the earlier exact six-divisor extremum proves g(n)≥3n−18. Those entries are lower bounds.

Sources: Chen and Korsky give the consecutive-slot definition for both functions in Section 1 of https://arxiv.org/html/2607.26450v2. The small all-row table is at https://isitsolved.com/journal/2611.00471/erdos-711-exact-f-n-for-n-22-lower-bounds-to-n-400-and-what. The six-divisor formula is in the worker’s earlier short-obstructions/six-row-extremum.md.
