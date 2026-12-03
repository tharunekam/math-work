# Conditional binary classification and the remaining alternative

## Verification

`ConditionalClassification.lean` passed pinned Lean 4.33.1 on its first check,
with exit code **0**. The common shared runtime lock was acquired immediately;
imports took 1.92 seconds. The three new theorem axiom reports contain only
`propext`, `Classical.choice`, and/or `Quot.sound`. No `sorryAx` occurs.

Verified source SHA256:

`48aca40c55e2462bba55abd8f5d5af833c264d1ce1ab7e5572e637899b81801e`

Exact receipt: `conditional-classification.receipt.json`.
Successful output: `conditional-classification.check.log`.
Reproduction: `bash coin/formal/check-conditional-classification.sh`.
Pinned compiler and package graph: `../../lean-runtime/manual-lean-path.json`.

The three earlier checked files are independently unchanged, and the full
`BinaryExtraBound.lean` is preserved as the new file's byte-for-byte prefix.
All three hashes are recorded in the receipt. No compiler or queued check
remains active.

## Exact conditional classification

`OMA.CoinMaximum489584.binary_of_unbounded_shortest_lengths` assumes:

1. S is a set of positive natural numbers.
2. Every a in S has b in S with `a < b <= 2*a`.
3. S satisfies UniqueSSR.
4. R(n) is a chosen shortest representation of every nonnegative integer n.
5. For every K there is an n with `K < card (R n)`.

It proves `S = Set.range (fun k : Nat => 2^k)`.

The unbounded-length hypothesis is explicit. This theorem does not infer it
from the root's unbounded-denomination-gap hypothesis. No R1 source, reduction
hypothesis, or least-departure theorem is imported or assumed.

## Proof

The positive representation of 1 must contain a coin equal to 1: it is nonempty,
and any member lies between 1 and its total sum 1. This is isolated in
`one_mem_of_positive_rep`. The growth condition then makes S unbounded by the
previous strict-successor lemma.

Induct on the binary prefix. Suppose every power through `2^k` belongs to S.
Growth supplies a coin b with `2^k < b <= 2^(k+1)`. If the last inequality were
strict, the previously checked binary-extra theorem would bound every shortest
length by k, contradicting hypothesis 5. Hence b is exactly `2^(k+1)`. This
establishes every power of two as a coin.

For the reverse inclusion, take any a in S. The elementary inequality
`a < 2^a` and the checked binary-finset construction give a finite set T of
powers of two whose sum is a. Since all powers are now known to lie in S,
both T and the singleton {a} are finite subsets of S with the same sum. The
checked dissociation theorem under unbounded shortest lengths forces
`T = {a}`. Membership of a in T therefore identifies a with a power of two.

## Exhaustive alternative

`OMA.CoinMaximum489584.binary_or_bounded_shortest_lengths` assumes conditions
1-4 above, without condition 5, and proves:

`S = Set.range (fun k : Nat => 2^k) OR exists K, forall n, card (R n) <= K`.

This is an exhaustive disjunction. The proof splits on the existence of a
global finite bound; its negation supplies condition 5 and hence the conditional
classification. The theorem does not need the root's gap condition.

## Exact unresolved obligation

For the full registered root, the remaining task is to exclude the bounded-
shortest-length alternative using the additional unbounded-gap hypothesis.
A sufficient general bridge would say that, under conditions 1-4, a global
finite bound on shortest lengths forces a uniform bound on successive coin
gaps:

`exists D, forall a in S, exists c in S, a < c AND c <= a + D`.

That bridge has NOT been proved here. In particular, the formally checked
dichotomy is auxiliary research, not a full MO 489584 solution, an official
checker acceptance, or an upstream submission. The registered root already
has three reductions; this file is retained for integration into a full proof.
