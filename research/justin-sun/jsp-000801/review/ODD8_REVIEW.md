# Review of the exact eight-odd theorem

The two direct programs in `theory/odd8` were read and replayed by the root
reviewer. Both terminate successfully. They implement different cone
constructions and traverse different branch orders. Their exact source hashes,
invocations, and raw outputs are in `odd8-replay/RECEIPT.json`. Both programs
were produced in the theory lane; independent review here is not a claim of
independent authorship of the two implementations.

## Mathematical coverage

For distinct positive odd integers, any nonzero ternary relation on a set of
five uses an even number of terms. It cannot use two: positive values exclude
opposite sums and distinctness excludes equality. Thus it uses four. On four
ordered positive values a<b<c<d, the only possible relations up to overall sign
are a+d=b+c and a+b+c=d. The ten equations on every five-subset therefore cover
every possible failure of dissociation. No hypothesis about maximum bases,
bounded heights, or prior small-cardinality results enters this reduction.

Both programs impose strict positivity of the eight successive gaps. Their
closed orthant sections have a strictly positive point exactly when every
coordinate is positive on some ray. A form which is nonzero on this span can
vanish at a strictly positive point only if it takes both signs on the rays.
Indeed, a positive point is in the relative interior of the orthant section;
a nonzero functional weakly of one sign cannot vanish there. Thus discarding
equations of one weak sign loses no strictly ordered solution. Selecting one
unresolved five-subset and branching over its remaining equations is exhaustive.

The clipping implementation retains all zero rays and the pairwise
intersections from rays of opposite signs. These span the section. In an
orthant section by a linear subspace, extreme rays are exactly the feasible
vectors with minimal coordinate support. If two nonproportional feasible
vectors share a support, subtracting a suitable positive multiple makes a
coordinate vanish while preserving nonnegativity, so their support is not
minimal. Consequently dropping strict supersets and duplicate equal supports
preserves precisely the extreme rays.

The other implementation recomputes rays from the equations alone. For r
independent equations, every extreme ray is obtained by adding 7-r independent
zero-coordinate equations and taking signed maximal minors of the remaining
r by r+1 matrix. A branch equation takes both signs, so it increases equation
rank. Every candidate minor vector is checked for one weak sign. Enumeration
includes all coordinate choices. Its cache uses the entire normalized ray set,
which determines the section and all subsequent equation behavior.

Both exhaustive traversals return the same sole admissible value ray,
(1,2,3,4,5,6,8,9). Any integer realization on this ray has integer scale because
its first coordinate is 1. Its second coordinate is therefore even. This
contradicts the all-odd hypothesis. All other branches exhibit a five-subset
on which none of the ten necessary relations can hold. This proves that every
eight distinct positive odd integers contain a dissociated five-subset.

## Scope and lower witness

Direct subset-sum checks verify that the seven odds 1,3,5,7,9,11,13 have
dissociated dimension four: the quartet 1,3,5,11 is dissociated and every one
of the 21 five-subsets has a collision. Thus the maximum all-odd cardinality
with dimension four is exactly seven.

The positive-real fourteen-point corollary additionally uses the earlier
seven-positive theorem and the rational specialization argument. The named
thirteen-positive lower example retains BAKKAOUI's prior attribution. Neither
of those reductions is needed for the standalone eight-odd theorem reviewed
here. At this receipt, an end-to-end Lean proof is being compiled separately;
this review itself is an exact computational proof audit, not a Lean receipt.
The unrestricted Erdős 963 conjecture is still open in this work.
