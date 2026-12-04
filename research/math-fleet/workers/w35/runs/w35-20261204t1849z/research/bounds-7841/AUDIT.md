# Independent review of the q = 7841 discovery tree

The finite-data audit passes. The recorded tree is complete under the stated
mathematical invariants: 27 binary branches, 23 strict upper-bound
contradictions, and 5 abundance contradictions. There are 55 reachable nodes,
no shared children or cycles, and no unresolved leaves. This is an independent
arithmetic and logical review, **not a Lean verification receipt**.

## Scope and reproducibility

Command run from the workspace root:

```text
python3 w35-work/bounds-7841/audit_tree.py
```

Exit status: 0. The audit uses elementary trial division, complete successor
saturation, exhaustive finite candidate enumeration, and Python `Fraction`.
It imports neither `discover.py` nor SymPy. Source hashes, canonical ancestor
hashes, arithmetic counts, and exact margins are recorded in
`audit-tree-budget.json`. The complete discovery artifact reviewed is
`tree-budget.json`; the other tree variants are outside this receipt.

## Necessary hypotheses

The intended contradiction helper needs all of the following:

- Every member of the finite set P is prime and is not 2.
- 5 is not in P. This comes from the middle conclusion of canonical `setup`;
  it must not be discarded when integrating this helper.
- The exact balance equation is
  `(2^m+1) * 626 * product(p+1) = 2^(m+1) * 625 * product(p)`.
- 470461 divides `2^m+1` and 5 divides `2^m+1`.
- `m >= 32`, to replace the seed ratio by `1 + 1/2^32` in the recorded upper
  bounds. The target's `m >= 128` supplies this immediately.

Both seed divisibilities follow from
`2^(2*7841)+1 | 2^m+1`: independently checked modular exponentiation gives
`2^15682 = -1 mod 470461` and `2^15682 = -1 mod 5`. The integer 470461 is prime
by trial division. No additional congruence assumption on m is needed once
that divisibility is available.

## Forced starting set and blocked roots

The initial set is exactly the closure of the two forced roots 470461 and 313.
The root 470461 enters P by canonical `facts` conclusion S2. The kernel root
313 enters P by S7 because `626 = 2 * 313`.

| Prime p | Factorization of p + 1 |
| --- | --- |
| 470461 | 2 * 235231 |
| 235231 | 2^5 * 7351 |
| 7351 | 2^3 * 919 |
| 919 | 2^3 * 5 * 23 |
| 23 | 2^3 * 3 |
| 3 | 2^2 |
| 313 | 2 * 157 |
| 157 | 2 * 79 |
| 79 | 2^4 * 5 |

Every odd prime factor other than 5 of a known successor enters P by S1.
Every listed prime and factorization was checked independently. No successor
may contain the root 470461, by S4, or the root 313, by S8. The starting
successor product uses exactly two factors of 5, from 919+1 and 79+1.

## Closure obstructions

The audit computes the complete forced successor set before checking
obstructions. This differs from the discovery routine's incremental
predecessor dictionary. It validates each recorded obstruction itself, rather
than accepting any unrelated contradiction in that set.

- A newly forced prime below the current threshold contradicts the invariant
  that all P-members below the threshold are already in I.
- A repeated odd non-5 prime in one successor contradicts S6.
- A common odd non-5 child of distinct known successors contradicts S3.
- An incoming successor to either blocked root contradicts S4 or S8.
- At least four successor factors of 5, together with the seed's factor of
  5, contradicts `budget_kernel5`.

The actual tree contains 544 collision records, 241 successor-square records,
575 five-budget records, 495 threshold records, and one blocked-root record,
counting branch omissions and beta-parent rejections together. All pass.

## Why the five-budget exponent is 3 - c5

The original canonical `master5` has exponent `4 - c5`; it alone does not
justify `tree-budget.json`. A strengthened version is a genuine remaining
Lean obligation. Let Z be the outside-I leaves whose successors are divisible
by 5. The sets I and Z are disjoint subsets of P. The known product gives
`5^c5 | product_I(p+1)`, and each member of Z contributes one factor of 5.
The seed contributes another. If `c5 + card(Z) >= 4`, then

```text
5^5 | (2^m+1) * product_(I union Z)(p+1),
```

contradicting `budget_kernel5`. Consequently `c5 + card(Z) <= 3`, which is
exactly the replacement needed in the canonical proof of `master5`.

Each visited node has c5 <= 3, so the natural subtraction in exponent
`3 - c5` is harmless. The code's `max(0,3-c5)` introduces no unverified
exception for any node in this artifact.

## Beta bounds and parent completeness

Define A(c)=(c+1)/c and B(c)=(c+1)/(c-1). For c outside I, use beta(c)=B(c).
For every c in I, the audit verifies A(c) <= beta(c) <= B(c).

For roots, beta=A because an incoming successor is impossible. For a child
of a known parent, S3 forces any incoming parent to equal the known one. If
there is a smaller odd non-5 child of that parent, canonical master5's
minimal-child hypothesis is impossible, so beta=A is sufficient. Otherwise
beta(c)=A(c)*beta(parent). Children are strictly smaller than their odd prime
parents, so descending computation has no circular dependency.

For an unknown parent, every possible odd prime parent is `p=2*k*c-1`.
Any such parent below the threshold is already excluded unless in I, and the
absence of a known parent rules out the latter case. The audit independently
enumerates every k from 1 up to the asserted lower bound t. Composite
candidates and candidates with a smaller odd non-5 child cannot be relevant.
Every remaining prime candidate below t has a concrete closure obstruction.
This establishes p>=t. The monotonicity of B and canonical `step_ge` justify
`beta(c)=min(B(c),A(c)*B(t))`: if the minimum is B(c), the master's strict
beta hypothesis is false; otherwise the required edge inequality follows.

All 160 unknown-parent bounds were checked over 26,213 integer candidates.
There are 710 recorded rejected prime parents and another 94 prime parents
excluded directly by the threshold. The cutoff t need not itself be prime;
the proof requires only that no admissible parent lies below it.

## Upper and lower inequalities

IL is exactly the set of known primes whose successor has no odd prime
factor other than 5. Ms contains every eligible member of {3,7,31,127} outside
I. The z-bound follows from canonical `zleaf_cases`: q is one of
19,79,199,499 or is at least1249, together with the threshold and known-set
exclusions. The unchanged Mersenne tail factor 2048/2047 is taken from
canonical `master5`.

The exact upper expression at each node is the amended master bound with
the seed ratio enlarged using m>=32. All 23 upper leaves satisfy a strict
inequality below2. The narrowest margin, at node40, is

```text
4873004930227793360370038 / 54051822697019579901208976571
```

approximately0.00009015431278872472.

For a known subset I, divide the balance equation by its positive denominator:

```text
2 = (1+1/2^m) * (626/625) * product_(p in P)((p+1)/p).
```

The seed factor is strictly greater than1 and every omitted factor is at
least1. Therefore `(626/625) * product_(p in I)((p+1)/p) < 2`.
This validates the discovery closure test `lower >= 2`; a corresponding
weighted subset abundance lemma still needs to be compiled in Lean. All five
recorded lower closures are actually strict: the smallest excess, node44, is
`14761002486 / 8788712520965`, approximately0.0016795409396755695.

## Branch completeness and remaining work

At every branch, the audit enumerates every prime from the current threshold
up to the branch prime. Each is already known, is the excluded prime5, or
has a validated closure obstruction. All 1,146 recorded omitted primes are
accounted for, with no gaps or duplicates. The exclude child keeps I; the
include child is precisely its full forced closure. Both advance to p+1, so
the threshold invariant propagates in either case. The two membership cases
are exhaustive, and all55 nodes are reachable exactly once.

No gap was found in the finite tree or its mathematical interpretation under
the hypotheses above. The pending formal work is substantial but concrete:
the strengthened master lemma, weighted abundance lemma, prime and modular
certificates, closure obstruction proofs, beta edge conditions, threshold
case splits, and exact rational inequalities must all pass the canonical
Lean checker. The discovery docstring currently says "unchanged master5";
that wording is inaccurate for `--n-five-budget` and should be corrected.
