# Generic digit-extension lemma

Session `sess-20261210-0037-a639` owns this isolated helper for the existing
Sun four-square digit-peeling argument. The mathematical peeling construction
and numerical certificates remain credited to their original authors.

The source is intended for `lemmas/SunDigitPeelingA639.lean` and uses only the
released Lean core libraries. This note describes the theorem statements;
verification status is determined by the separate actual compiler and kernel
receipts, not by this note.

## Exact scope

`digit_survivors_bound` takes the genuine digit domain `List.range q`. Each
constraint is an arbitrary Boolean function, with a hypothesis that any two
digits it excludes are equal. The surviving list has at least `q - rows.length`
entries. Filtering preserves the duplicate-free digit domain, so the entries
are distinct values. Repeated constraints are allowed and consume separate
positions in the conservative deletion budget.

`digit_survivor_exists` gives an actual digit below `q` avoiding every constraint
when `rows.length < q`.

`extensions_count` permits a different list of constraints, digit list, and
Boolean exclusion predicate for every partial assignment. When each fiber has
`q` choices and at most `k` single-value exclusions, the list of tagged surviving
extensions has length at least `prefixes.length * (q-k)`.

`extensions_nodup` proves that these are distinct tagged assignments when the
partial assignments and their digit lists are duplicate-free. The tag records
the complete old partial assignment; different fibers cannot collide.

## Proof structure

The count of a union of two Boolean predicates is bounded by the sum of their
counts. Induction on the constraint list bounds the blocked count by its length.
The blocked and surviving counts sum to the entire digit-domain length. This
gives the truncated-subtraction lower bound without requiring a positive radix
or a strict budget. The existential corollary adds the strict budget.

The multi-fiber bound follows by induction on the prefix list, adding each
fiber's lower bound. Pairwise distinctness follows from distinctness within
each filtered digit list and the distinct first coordinates of different tags.
No probabilistic independence, disjointness of exclusions, prime assumption,
or chosen ordering of the exclusions is used.

## Integration boundary

This module does not by itself establish the 575 prime-order table, the 231
peeling steps, the core union-bound certificate, CRT reconstruction, positivity
of the original residuals, or the registered universal H2. A caller must show
that each deleted arithmetic constraint has at most one forbidden digit on
each retained assignment. The finite certificate and its interpretation are
separate obligations.

## Public theorem audit list

All names have the prefix `SunDigitPeelingA639.`:

- `mem_surviving`
- `countP_le_one_of_unique`
- `blocked_count_le`
- `surviving_length_lower`
- `surviving_nodup`
- `digit_survivors_bound`
- `digit_survivor_exists`
- `extensions_count`
- `extensions_nodup`

