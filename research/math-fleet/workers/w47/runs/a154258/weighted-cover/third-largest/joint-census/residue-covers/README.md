# Two residue classes per exceptional period

Let a sorted tuple of positive periods be `r`. For each proper subset of its indices, preserve those periods and let `L` be their joint lcm, with the empty lcm equal to one. A remaining period `r_i` then has length `q_i = r_i / gcd(r_i,L)`. This census asks whether one can cover every point of the finite cyclic orbit by assigning at most two residue classes modulo each remaining `q_i`. Each choice of preserved subset may have a different assignment. A Fibonacci application must supply these finite cyclic covers on the fibers it uses.

| Number of periods | Capacity tuples examined | Cover on the initial fiber | Cover on every fiber | Distinct surviving lcms | Greatest lcm |
|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 2 | 2 | 2 | 2 |
| 2 | 7 | 7 | 7 | 5 | 6 |
| 3 | 34 | 34 | 34 | 11 | 18 |
| 4 | 233 | 220 | 220 | 21 | 54 |
| 5 | 2,417 | 1,942 | 1,900 | 36 | 162 |

The unique extremal tuples in the four- and five-period cases are `(3,9,27,54)` and `(3,9,27,81,162)`. The maximal orbit size equals the maximal joint lcm in both cases. The capacity catalogue and its two generating algorithms are in the parent directory.

## Exact search

`residue-cover-lib.js` checks feasibility by branching on an uncovered point and including a residue class that covers that point. Every solution contains at least one of these classes. For each period the sum of its largest available residue counts bounds the number of additional points its remaining class slots can cover. This bound also applies after fixing a candidate class at the chosen point. If the sum across periods falls below the number of uncovered points, the branch fails.

Coprime connected components of the period gcd graph can be tested separately. If every component misses a point, the Chinese remainder theorem assembles their missed residues into a point missed by the whole family. If a component covers, the whole family covers. Translation and reflection allow the first period's two selected residues to be fixed as zero and `d` with `1 ≤ d ≤ floor(r/2)`. A one-class choice can be extended by a second residue when `r≥3`; a period at most two immediately covers.

`cover-sat.py` independently constructs a Boolean variable for every possible selected class. A sequential cardinality encoding limits each period to two selected classes. Every point of the common orbit gives a disjunction of the classes covering it. The program runs CaDiCaL and checks each satisfying assignment directly against the original constraints. For every tuple through five periods, this encoding returned the same full-fiber and all-fiber result as the residue search. The per-size transcripts list the number of distinct CNF instances and the solver version.

## Replay

Run from this directory, next to the capacity catalogue's two JavaScript programs and its complete tuple outputs.

```sh
node ../joint-census.js 5 > capacity-5.json
node exact-census.js capacity-5.json > replay-5.json
CADICAL=/path/to/cadical python3 cover-sat.py capacity-5.json replay-5.json
```

The solver used for the cross-check was CaDiCaL 2.1.2 from the stock Lean 4.33.1 toolchain. The finite catalogue is a computational result and the general fiber counting and joint-period bounds are separately checked in Lean.
