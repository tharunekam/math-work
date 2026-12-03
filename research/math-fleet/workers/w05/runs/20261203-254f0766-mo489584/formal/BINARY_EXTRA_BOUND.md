# Binary prefix plus an extra coin: global shortest-length bound

## Source and verification status

`BinaryExtraBound.lean` contains the previously checked
`GlobalLengthBound.lean` byte-for-byte as its initial prefix. Neither earlier
checked file is modified. The current verification status and exact source
hash belong to `binary-extra-bound.receipt.json`. The entire standalone file
passed pinned Lean 4.33.1 with exit code **0** on its first actual compiler
invocation. All four new theorem axiom reports contain only `propext`,
`Classical.choice`, and/or `Quot.sound`; no `sorryAx` occurs.

The successful output is `binary-extra-bound.retry.log`, which records lock
acquisition at 2026-12-03 09:05:27 UTC and 5.63 seconds for imports. The earlier
`binary-extra-bound.check.log` records a 600-second lock timeout (exit 75) in
which Lean never started. Both outcomes are retained honestly in the receipt.
No compiler process remains active and no additional check has been launched.

Verified source SHA256:

`8075a80d56ebcadb2970693e33ba7a7571802740822c7e11e3c6da4c241d8373`

The two earlier independently preserved source hashes remain:

- `GlobalLengthBound.lean`:
  `31389ff813c95dbf69ac15602cb8f6f1666af449f399dc2b4b0cd9242b977712`
- `MaximumPrincipleMinimal.lean`:
  `ed15b98062bef682f98ed89620af32be8c4991e80f2f112c0375ab2bca325c21`

Reproduction: `bash coin/formal/check-binary-extra-bound.sh`. This uses the
pinned direct compiler wrapper with common shared flock, a read-only filesystem
sandbox, and explicit bounded waits. Compiler and all nine dependency pins
are recorded in `../../lean-runtime/manual-lean-path.json`.

## Constructive binary representation

`exists_binary_finset k n hn` assumes only `n < 2^k` and proves that there is a
finite set T such that every member is `2^i` for some `i < k`, its multiset sum
is n, and its cardinality is at most k.

The induction starts with n=0 when k=0. At the next step, if n is below `2^k`,
the previous set works. Otherwise apply the induction hypothesis to `n-2^k`
and insert `2^k`. Every old power has smaller exponent, so the new member was
not present; the new sum is n and cardinality increases by exactly one.

## Main implication

`global_length_bound_of_binary_extra` assumes:

- S is a set of positive integers, unbounded above, with UniqueSSR;
- R(n) is a chosen shortest representation of each nonnegative integer;
- `2^i` belongs to S for every `i <= k`;
- C belongs to S and satisfies `2^k < C < 2^(k+1)`.

It concludes `card (R n) <= k` for every n. It does not require that C is the
least extra coin. The same conclusion therefore applies to the first extra
coin furnished by the registered R1 reduction.

Set `B=2^k`. Construct a finite binary set D summing to `C-B`, with all elements
strictly below B. Since C>B, D is nonempty. Then `T={B} union D` has at least
two elements, every element is a coin at most B, and its sum is C. The
singleton multiset U={C} is an explicit strictly shorter representation of
that same sum.

For every n<B, the constructive binary lemma gives a valid representation
with at most k elements. Minimality of R(n) transfers that upper bound to its
length. The earlier global bound theorem now applies with threshold A=B,
bound K=k, finite witness T, and shorter multiset U.

## Interface with R1.least_departure

The wrapper `global_length_bound_at_least_departure` uses exactly the root
hypothesis conjunction:

1. every member of S is positive;
2. every a in S has a successor b in S with `a < b <= 2*a`;
3. S has the root's unbounded-gap property;
4. S satisfies UniqueSSR.

The required additional parameters are k, C, chosen shortest representations R,
and these exact outputs from `R1.least_departure`:

- `C in S`;
- `2^k < C`;
- `C < 2^(k+1)`;
- `forall i <= k, 2^i in S`.

The R1 conclusions `3 <= k`, minimality of C among nonpowers, the bound by the
initial witness z, and the three-summand obstruction are unnecessary for this
intermediate implication. The gap hypothesis is retained in the wrapper to
match the root conjunction, but is unused by the stronger underlying theorem.
Unboundedness of S follows from membership of 1 and the strict-successor part
of condition 2, via the separate induction lemma
`coin_set_unbounded_of_successor`.

No R1 source is imported into the standalone verification: the wrapper's
hypotheses are explicit, so it can later be combined with the checked registered
reduction without depending on that reduction's unproved H1/H2 assumptions.

## Remaining root obligation

This theorem proves bounded shortest lengths from a departure. It does not
show that those bounded lengths contradict the root's unbounded denomination
gaps. That infinite bridge remains separate. This artifact is auxiliary
research, not a full solution, official checker acceptance, or submission.
