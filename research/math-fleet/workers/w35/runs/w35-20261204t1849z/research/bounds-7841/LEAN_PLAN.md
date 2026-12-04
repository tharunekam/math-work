# Exact q = 7841 exclusion: finite abundance certificate

## Scope and current status

The intended result is the exact q = 7841 case of worker w35's claimed
Erdos1052 leaf. It is not a proof of the full Erdős problem. The complete
candidate source is `../Chain7841.lean`, SHA256
`87b636d09be2f941e749bd94768ebf783cfc4b2905e881755301503b91283c31`.
This first version has 350,978 bytes and 65 theorem declarations. It has
no proof placeholders, but its complete Lean compilation is still pending.
Python arithmetic checks and independent mathematical review are discovery
validation, not a Lean acceptance receipt.

The final balance theorem explicitly requires `5 ∉ P`, as supplied by the
canonical `setup` theorem. Its other premises are the exact prime-set balance
and `2^(2*7841)+1 ∣ 2^m+1`. The n-level wrapper preserves the canonical
unitary-perfect, unique square-prime, five-adic exponent-four, and two-adic
residue hypotheses.

## Forced core

The initial divisor is 470461. Its forced successor chain is
470461, 235231, 7351, 919, 23, 3. The fixed factor `1+5^4=626` also forces
313, 157, and 79. Canonical `facts` supplies all membership transfers,
uniqueness of a predecessor for odd primes other than 5, square exclusions,
and the prohibitions on any predecessor of 470461 or 313.

The successor values of 919 and 79 already supply two factors of 5. The
initial factor `2^m+1` supplies a third. Thus only one additional factor of
5 can occur in the remaining successor product. A prime 23 in the chain is
not itself a contradiction: it is the unique known predecessor of 3.

## The two abundance refinements

`w35_weighted_abund` proves, for each known subset A of P,

```
K' * ∏ p ∈ A, (p+1) < 2*K * ∏ p ∈ A, p.
```

This retains the factor `K'/K=626/625` discarded by the earlier
`S_abund` estimate. Its proof is the direct product comparison from the
same exact balance equation.

`w35_master5_even` copies the pinned `master5` proof, with the extra premise
`5 ∣ 2^m+1`. It uses the already proved `budget_kernel5` to bound the number
of remaining five-bearing leaves by `3-c5`, rather than `4-c5`.
All other parts of the master inequality are unchanged. The initial
divisibility also implies `m ≥ 32`; `w35_fin32` uses the corresponding
exact rational bound on `1+2^(-m)`.

The four refinement lemmas were first frozen separately in
`../Chain7841Bounds.lean`, SHA256
`28d126ebeb53f907a28ff2592659ff728fea56f82c240b579f36325fbd72a5fc`.

## Finite tree

`tree-budget-k256.json` has 55 nodes: 27 binary membership branches,
23 upper-abundance contradictions, and 5 lower-abundance contradictions.
The largest branching prime is 7927. Every inclusion branch adds just its
branching prime to the known set. The mathematical weights use the canonical
`step_ge` inequality, exact known predecessors, and the canonical
minimal-successor-factor condition.

`generate_tree.py` emits the node theorems in reverse tree order, so every
child is already proved when its parent is checked. Every node receives the
same exact balance premises, membership of its explicit known set, and an
explicit statement that every smaller prime in P lies in that set.

## Compact finite exclusion certificates

For a node with known set I, threshold t, selected prime-witness set C, and
known predecessor pairs D, the predicate G0(p) asserts these necessary
conditions for p to belong to P:

* p is prime and differs from 2 and 5;
* if p < t, then p belongs to I;
* no c in C has `c*c ∣ p+1`;
* for every pair (c,r) in D, `c ∣ p+1` implies p = r;
* if p is outside I, then `5^(4-c5)` does not divide p+1;
* neither 313 nor 470461 divides p+1.

Every c in C is separately proved prime and different from 2 and 5.
Every pair in D is separately proved to record a prime successor factor
of a known member of I. These are closed finite arithmetic propositions.

Define G(d+1)(p) to mean G0(p) and Gd(c) for every selected witness c that
divides p+1. Canonical successor transfer proves that all actual members of
P satisfy every finite depth of this predicate. C need not contain all
successor factors; selecting fewer factors only weakens the necessary
condition. The generated certificate uses depth at most three.

The finite predicates validate every threshold transition and every
unknown-parent lower bound. Parent searches enumerate `p=c*k-1`, with a
finite coefficient bound derived from `p < bound`. The global minimal-child
hypothesis implies the restricted comparison against C. There are 23,362
finite arithmetic cases in total, with at most 176 selected witnesses in
one node. The Lean source proves these assertions using `decide +kernel`,
never a native decision axiom or an external computation oracle.

The generic condition lemmas were first frozen separately in
`../Chain7841Conditions.lean`, SHA256
`81591eb51884439736a82b7a659b6c3ae1d9c0c57e476f39879a35ee15fa700f`.

## Reproduction and validation boundary

The discovery source and finite-certificate source are untrusted generators.
Their outputs are checked again as ordinary Lean propositions. The sequence
is:

```
python3 w35-work/bounds-7841/discover.py --max-nodes 2000 --max-threshold 10000 --m-lower 32 --weighted-lower --n-five-budget --search-k 256 --output tree-budget-k256.json
python3 w35-work/bounds-7841/build_finite_certificates.py
python3 w35-work/bounds-7841/generate_tree.py
```

Do not rerun a generator over a frozen source while its hosted compiler job
is in progress. A compiler receipt must identify the exact source hash,
toolchain, original ancestor commit, command, exit status, and all theorem
axiom reports before this candidate can be marked checked. Even a successful
helper compile does not constitute official acceptance of the full target.
