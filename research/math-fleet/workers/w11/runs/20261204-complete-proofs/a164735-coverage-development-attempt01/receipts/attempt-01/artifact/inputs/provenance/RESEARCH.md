# Kaprekar coverage: exact arithmetic route

Target: `oeis-a164735.R1.H2.R1.H1`.

This is research toward the remaining coverage theorem. It is **not** an
officially checked proof, a new reduction, or a claim that the generating
function conjecture is solved. The exact queue, author-pending queue, and
quoted upstream PR search were clear when checked by the algebra worker on
2026-12-04 at approximately 00:24 UTC. The parent handles any lease and checks
prior desk notes before publication.

The source paper, Kauers and Koutschan, *Some D-Finite and Some Possibly
D-Finite Sequences in the OEIS*, JIS 26 (2023), §6.8, constructs the two known
families but leaves their exhaustiveness conjectural. Its discussion on
pp. 38–39 explicitly allows the possibility of further patterns at larger
widths. Source:
<https://cs.uwaterloo.ca/journals/JIS/VOL26/Koutschan/kout4.pdf>.

## Exact transition from digit counts

Let `h_i` be the input count of digit `i`, let `n = sum h_i`, and let
`P_i = sum_{d<i} h_d`. In the ascending digit word, digit `i` occupies
`[P_i,P_(i+1))`. In its reversed word, digit `j` occupies
`[n-P_(j+1),n-P_j)`. Thus the number of strict matched pairs `(i,j)`, `i<j`, is

```
p_ij = max(0, min(P_(i+1), n-P_j) - max(P_i, n-P_(j+1))).
```

Put `k_d = sum_{j-i=d} p_ij`, `K = sum_{d=1}^9 k_d`, and `z = n-2*K`.
The sorted input has `K` strict pairs and a central constant run of length
`z`. Let `H` and `L` be the largest and smallest gaps with positive count.
For a nonconstant input these satisfy `1 <= L <= H <= 9`.

The canonical `word_histogram` theorem gives the following exact output
counts, with `k_0=0` and brackets denoting indicator values:

```
F(h)_i = k_i + k_(9-i) + z*[i=9]
         + [i=10-H] - [i=9-H] + [i=L-1] - [i=L].
```

This formula includes the two borrow endpoint corrections. The output has
full width precisely when `K>=2` or `H>=2`: with at least two strict pairs
the last digit is `H`, and with exactly one it is `H-1`. The constant-input
case cannot occur in a nontrivial periodic orbit.

All counts in the solver are unbounded integers constrained to be
nonnegative. There is no finite width cutoff.

### Equivalent finite support formulation

An alternative encoding uses the 45 pair multiplicities `p_ij` directly.
For populated pairs `(i,j)` and `(k,l)` with `i<k`, impose `j>=l`.
These are exactly the noncrossing supports that can be ordered with low
digits increasing and high digits decreasing. A central digit `c` with
positive multiplicity `z` must satisfy `i<=c<=j` for every populated pair.
The input count equation is then

```
h_d = sum_{i<j, d in {i,j}} p_ij + z*[c=d].
```

This avoids nested min/max expressions. A formal proof must still show the
connection to the canonical sorted word; no external solver result is used
as an axiom or as an official acceptance receipt.

## Structural lemma: at most one zero in each unbalanced phase

This deduction was independently reviewed by the algebra worker.

The gap-9 pairs are exactly `(0,9)`, so
`k_9 = min(h_0,h_9)`. Also `H=9` exactly when `k_9>0`.
Consequently the output zero count is

```
F(h)_0 = max(k_9-1,0) + [L=1] <= max(h_0,1).
```

The height `max(h_0,1)` cannot increase along an orbit. On a three-cycle
it must therefore be constant. Suppose one phase had at least two zeroes.
All three phases would have the same zero count at least two. Equality in
the displayed bound then forces `L=1` and `k_9=h_0>=2` on every edge.
Hence every edge also has `H=9`. For `(H,L)=(9,1)` the four endpoint
corrections cancel identically. Every output therefore has balanced
interior digit counts, contradicting the assumption of an unbalanced
phase. Thus every phase of an unbalanced three-cycle has `h_0<=1`.

The same endpoint calculation strengthens the existing general surplus
bound from `h_9-h_0>=-2` to `h_9-h_0>=-1`: the correction in

```
F(h)_9 - F(h)_0 = z + [H=1] - [L=9] + [H=9] - [L=1]
```

is always one of `-1,0,1` under `1<=L<=H<=9`.

## Exact family predicates

The existential parameters can be eliminated without approximation:

* A: `h0=1,h2=0,h7=0,h9=0,h3>=1,h4>=2`, together with
  `h5=h4-1,h6=h3+1,h8=h1+1`. Recover
  `(a,b,c)=(h1,h3-1,h4-2)`.
* B: `h0=1,h4=0,h5=0,h9=0,h2>=2,h3>=1`, together with
  `h6=h3,h7=h2-1,h8=h1+2`. Recover
  `(a,b,c)=(h2-2,h3-1,h1)`.
* C: `h0=0,h1=0,h8=1,h9=0,h2>=2,h3>=1,h4>=1`, together with
  `h5=h4,h6=h3+1,h7=h2-2`. Recover
  `(a,b,c)=(h4-1,h3-1,h2-2)`.

The total width in each case is automatically `8+2*(a+b+c)`.

## Certificate status and remaining work

`presburger_search.py` records the exact SMT query and result for each run.
It asks for a nontrivial unbalanced three-cycle outside the three families.
The first two global queries, including the second query with the reviewed
zero-count bound, timed out after 55 seconds and returned **unknown**.
No counterexample or proof follows from those results.

`signature_graph.py` resolved all 441 one-step edge queries between the 21
canonical signatures in about 26 seconds. The resulting graph still admits
many possible three-walks; an edge witness for each step need not use
compatible digit counts across the three steps. Thus the graph alone is
insufficient to establish coverage.

To complete H1, the outstanding requirements are a complete arithmetic
classification certificate, a Lean proof relating that certificate to the
canonical histogram transition, and an accepted official checker receipt.
None of those outstanding requirements is replaced by the solver output.
