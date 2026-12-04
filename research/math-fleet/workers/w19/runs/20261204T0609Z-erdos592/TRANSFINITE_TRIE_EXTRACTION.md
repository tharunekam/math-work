# Well-founded branching and core tails

Historical derivation. The full four-block construction and independent replay now pass. See [the current proof](../RELATIVE_TRIES.md).

Original status: the four-successor witness is tracked by W19SuffixNegative; the
remaining constructions below are mathematical plans unless an explicit
Lean receipt is cited. None decides the three-summand ClassD problem.

## Bottom natural layer, without assuming common length

Choose a well-founded tree with empty nodes, singleton terminal leaves and
countably many naturally ordered children, with its lexicographic leaf
order equal to the countable ordinal A under consideration. A physical
word of a leaf is its finite sequence of actual child numbers. The path
can have arbitrary finite length, dependent on all previous choices: no
argument here selects a common length. Restrictions to subsets of leaves
retain the well-founded ambient tree (unlike unrestricted binary search
trees of dyadic codes, which can have infinite branches).

For any monotone natural first-coordinate key on a well-order, if the
whole set has type at least ω^(k+1), either one fiber has type at least
ω^(k+1), or arbitrarily large natural keys have fibers of type at least
ω^k. Otherwise choose a bound after all rich keys. Each individual fiber
in the finite prefix is below ω^(k+1), so the finite prefix is too. Each
of the countably many remaining fibers is below ω^k, so the tail is at
most ω^k, by principal addition and initial cuts. The full type is
therefore strictly below ω^(k+1). At k=0 the latter tail has no elements.

Induction on the ambient tree now gives k fresh, ordered leaf labels
in a single, true member of any family of type at least ω^k: in a large
single child, record that child number as physical filler before recursion
at the unchanged quota. In the other case, request a bound, mark a child
number exceeding it, and recurse in exactly that chosen child at quota
k−1. At quota zero select a true leaf and emit its whole remaining path
unmarked. Each recursion moves to a strict subtree, including the
unchanged-quota case, so all unary or otherwise skipped chains terminate.
The proof can thus work without asserting a common bound on skip lengths
or explicitly formalizing König's lemma.

This replaces the bottom ordinary word constructor by a model of
type A=ω^(ω^δ) for any positive countable δ. Three ordinary word layers
above it have type ω^(ω^(δ+3)). The first outer step uses a rich child
threshold β=ω^7 below A, including δ=1; successive top steps use the
same shifted finite budgets as for δ+4. The source-to-W4 map sends each
bottom tree leaf to its physical path and maps its three upper word layers
coordinatewise. The outermost word length stays fixed throughout the
preselected program. The resulting range would include δ+3 for δ>0;
it excludes the open δ=0, γ=3 case.

## General nonincreasing CNF blocks: transfinite rich/poor estimate

Write a later checkpoint exponent p and a new block σ=ω^ξ>0; the new
ordinal is (ω^(ω^p))^(ω^σ). Put A=ω^(ω^p), κ=ω^σ. If the preceding
checkpoint is d and its final block is at least σ, then d+σ≤p.
Use a finite threshold β=(ω^(ω^d))^K, K positive. This is strictly
between 1 and A, and

    β^(2·κ) = ω^(ω^(d+σ)) ≤ A.

Here multiplication by 2 is **on the left**. The finite factor K·2
is absorbed by κ. Equality is allowed when the preceding block is exactly
σ. In particular, β^(2·r)≤A for every r≤κ.

Build a well-founded ordered trie of rank κ over A choices. At successor
rank s+1 take A-indexed children of rank s. At a nonzero countable limit
take natural-indexed children of cofinal smaller ranks; embed ℕ as an
ordered subset of A, if an everywhere A-indexed model is required. Empty
unused children are harmless. The intended ambient leaf type is A^r.
Each actual path has only finitely many child labels. For lower extraction
these labels are the true A-element children, with their recursively
constructed lower-level physical raw traces. No full A-freedom is required.

Define k+1 levels of β-freedom with arbitrary common skipped prefixes and
actual continuation fibers. If a rank-r subtree has no k+1 levels then
its order type should be strictly below

    B_k(r) = A^k · β^(2·r+1).

For r'<r, 2·r'+1≤2·r, so the common upper bound on each child is
A^k β^(2·r). Rich child indices (having k remaining levels) have order
type θ<β. Their aggregate bound A^k β^(2·r) θ is strictly below B_k(r).
For k≥1, each poor child is bounded by A^(k−1) β^(2·r), and all keys
have type at most A. If β^(2·r)<A, multiplicative principality absorbs
that factor on the left of A; the poor aggregate is at most A^k. If
β^(2·r)=A, the poor aggregate is at most A^(k+1), still strictly below
B_k(r)=A^(k+1) β. When k=0, the poor children are empty. At a terminal
leaf the whole type is ≤1. The rich and poor subsets may interleave:
combine strict bounds with the already checked two-color indecomposability
of the pure omega-power B_k(r), not an ordinary concatenation assumption.

At r=κ one obtains a uniform finite-power threshold
B_k(κ)<A^(k+2), whereas the ambient type A^κ exceeds every fixed finite
power. The arithmetic, multiplicative boundary equality, and exceptional
k=0/r=0 cases were independently reviewed by the w19 environment agent.
The general tree/relative order, rank induction, β-rich program semantics
and final graph composition are not yet checked for this broader plan.

At the uppermost countable limit κ one may use the outer sum index i
as an independent numeric seed. Finitely many such fibers have type below
A^κ. If every remaining fiber were bounded by A^(k+2), their ordinal sum
would be ≤ A^(k+2)·ω < A^κ. Thus arbitrarily large preselected i have a
single sufficiently rich original fiber. This avoids assuming that the
eventual physical leaf count (and hence the physical outer word length)
is fixed on every branch of a program. The existing four-word graph uses
word length as its numeric seed, so this broader generalization must
explicitly generalize that interface to a separate seed. No same-length
thinning for a variable-height subtree is being assumed.

## Concrete next scope and interfaces

The four-successor theorem (module W19SuffixNegative) and the three-outer
construction have different bases. W19SuffixNegative includes δ=0 via
the independently verified four-core graph, and a positive δ via the
countable one-atom encoding. The three-outer endpoint is deliberately
restricted to **δ>0**. For instance, δ=ω gives γ=ω+3, which cannot be
written as δ′+4. An endpoint without that strict hypothesis would assert
a verdict for γ=3 which is not established.

The proposed stronger pipeline takes the prefix tree and its actual
ordered leaf type from W19PrefixTree/PrefixRepresentation. W19BranchRank
is a standalone local monotone-key split. W19PrefixPrograms returns a
finite causal Program on genuine members, and encodes every full path
as an ordinary bottom word. W19ThreeOuterBudget/Extraction are separately
parameterized by that bottom property. W19TreeBottom supplies the property
using order-isomorphism of the **source** ordinal alphabet to the tree
leaves (no order claim on the numeric-word image). W19ThreeOuterNegative
then uses the unchanged concrete first-run graph. Inspect per-module clean
source and axiom receipts before treating any of these as verified.

In the general relative-trie scheme, the lowest checkpoint can combine
all but the last three indecomposable CNF terms; it is at least as large
as the next block. Apply the natural-leaf result once there, then three
transfinite relative steps. A uniform finite threshold such as K+3 at each
checkpoint absorbs every finite arity in the two four-level target shapes.
The additional transfinite steps and independent-seed interface are still
proof obligations.
