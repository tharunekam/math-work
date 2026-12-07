# Every marked split-arc stabilizer has order at most three

Let D be a Steiner 2-(66,6,1) design. Let A be a maximal 27-point 3-arc with a marked Steiner triple subsystem S of size 13. The group of automorphisms preserving both A and S has order one or three. This applies to every one-factorization on the fourteen points of A outside S.

The stabilizer acts faithfully on S by [marked section rigidity](../../section-stabilizers/README.md). Its order divides 39 or 6 according to the type of S. The cyclic type has no involution. Each of the three involutions of the other type fixes precisely three points of S, as shown by the [small automorphism census](circle/markings.log) on the [two literal tables](../local-lines.mjs).

Suppose an involution g preserves the marked pair. Its three fixed S-points form a Steiner line F. Indeed the third point of the line determined by two fixed points is fixed. The unique six-block on F contains its three points and three points outside A. The involution preserves this odd triple of exterior points, so it fixes at least one of them, say x.

The nine arc triples on blocks through x form a parallel class of A. Exactly two of its triples lie in S. To see this, a triple outside S contains one point of S and two of the other fourteen points of A. Thus a parallel class uses seven such triples to cover those fourteen, leaving two triples in S. The two are disjoint.

One of these two S-lines is F. The other must also be invariant, since x and F are fixed. An involution acting on that other three-point set fixes at least one of its points. This is impossible because every fixed point of S already lies on F.

This excludes order two. An order-thirteen action on a marked split arc was excluded by the [exhaustive cyclic pencil calculation](README.md), with coordinates justified in [the general stabilizer argument](stabilizer.md). Cauchy's theorem now gives the asserted bound. In a nontrivial marked stabilizer the generator therefore fixes precisely three points of D and either five or eight blocks, with the distributions derived in that same general argument. For the [circle one-factorization](circle/README.md), order three is also excluded.

The [stock Lean source](MarkedInvolution.lean) verifies the combinatorial step on arbitrary point types. It proves that an involution preserving an injectively indexed triple fixes an entry, then applies this first to the exterior triple and again to the disjoint companion supplied by a fixed exterior pencil. Its assumptions record the geometric line and pencil incidences established above. [Kernel receipt](marked-involution-kernel.json)
