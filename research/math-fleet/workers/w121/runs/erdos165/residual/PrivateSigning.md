# Relative signing obstructions and private-signing pair geometry (g20)

This is auxiliary finite mathematics for the exact Erdős 165 root, not a solution of the asymptotic problem. Use the notation of SignedCycleSpace.md: a finite family of subspaces C_i of a binary vector space V obstructs a rank-preserving split iff the annihilators C_i^perp cover V*. Write r(K)=dim(sum_{i in K} C_i). Compress redundant members and work with an inclusion-minimal cover when indicated.

## Relative extension and the known essential-cover inequality

For a subfamily J, put B=sum_{i outside J} C_i. Suppose the complement admits an avoiding functional f0. If for all L subset J,
    dim((B+sum_{i in L} C_i)/B) >= |L|,
the independent-representative lemma (SignedCycleSpace.md) applied in V/B chooses v_i in C_i with independent quotient images. Prescribe a quotient functional on those independent images by k(v_i+B)=1-f0(v_i), and extend it to V/B by extending a basis. Pull it back to V. Then f0+k avoids every C_i: outside J the perturbation vanishes identically, and on J it takes value 1 at v_i. Thus under the displayed condition deletion of J preserves whether the family covers.

In particular every nonempty J in an irredundant cover satisfies
    r(F)-r(F\J) <= |J|-1.
This inequality is **known**, not a priority claim: A. E. Brouwer, Discrete Mathematics 59 (1986), 315–317, lemma on p.316, DOI 10.1016/0012-365X(86)90177-9, https://ir.cwi.nl/pub/2507/2507D.pdf . Here is the direct relative-representative proof for our setting. If it fails, take an inclusion-minimal offending J, so r(F)-r(F\J)>=|J|, while for every proper nonempty K subset J, r(F)-r(F\K)<=|K|-1. For L nonempty proper subset J take K=J\L; subtracting yields
    r((F\J) union L)-r(F\J) >= |L|+1.
For L=J the original failure gives the required bound, and L empty is automatic. The extension above contradicts irredundancy.

For the one-vertex split of a rank-extremal triangle-free graph, traces T=I intersect N(v), where I is maximum independent avoiding v, give subspaces spanned by e_x+e_y for x,y in T. The traces are nonempty. In a minimal non-two-colorable trace family on its fixed vertex union U, the sum for K consists precisely of even-parity vectors within each component of the hypergraph K (including isolated vertices). Indeed, path sums produce all pairs in a component, and those span its even-parity space; all generators preserve component parity. Thus r(K)=|U|-c(K). Minimality implies connectedness: if disconnected, some component must itself be non-two-colorable and its trace family would already cover. Consequently
    c(F\J)<=|J| for every nonempty J.
This also includes the singleton-trace degenerate obstruction. In an arbitrary split, projection to coordinates occurring only among J kills B, so the rank of that projection is at most |J|-1 for a minimal cover. These are graph-local consequences of the known rank inequality, not a new Ramsey coefficient.

## Conditional union bound: an additional deletion test

For arbitrary J, B as above, and any f0 avoiding the complement, consider the affine space A=f0+B^perp. Every functional in A still avoids the complement. For i in J put d_i=dim((B+C_i)/B). The event that f in A vanishes on C_i is empty if f0 is nonzero on C_i intersect B. Otherwise its probability under uniform f in A is exactly 2^(-d_i): the restriction to C_i of a perturbation vanishing on B ranges uniformly over the dual of (B+C_i)/B. This follows by extending a basis of that quotient. Therefore if F covers,
    sum_{i in J, f0|_(C_i intersect B)=0} 2^(-d_i) >= 1.
In particular if the sum over all i in J is <1 then deleting J preserves the cover status; if the complement is avoidable this follows from the union bound, and the converse is automatic.

This can certify safety even when the global normalized quotient count and independent-representative condition fail. In V=F2^4 direct sum F2^3, take five distinct hyperplanes in the first block with normals 1,2,4,8,3 (binary coordinates), and three distinct planes in the second block with normals 1,2,4. All are nonzero and inclusion-incomparable. No member has a private rank increment because the other members span both blocks. The global normalized sum is 5/8+3/4=11/8, exceeding 1+7/128; the first five members violate independent-representative Hall (rank 4). But the first block's relative union sum is 5/8<1, and after removing it the remaining sum is 3/4<1. Hence the family is avoidable. This is an abstract example, not a claim of realizability as candidate cycle spaces of a Ramsey graph.

## Pair geometry of private signings

Let P,Q be distinct essential members of a binary annihilator cover. Choose private signings f,g: f vanishes on P but avoids all other members, g vanishes on Q but avoids all others. For every remaining member C_i choose v_i in C_i with f(v_i)=g(v_i)=1. Such a vector exists for any pair of nonzero binary linear forms on C_i: choose a vector for each; if neither works simultaneously, their sum works.

Put T=span(v_i). For every functional h with h(v_i)=1 for all i, coverage requires h to vanish on P or Q. In particular f and g are in this affine slice. For every k vanishing on T exactly the following alternatives suffice:
* k vanishes on both P and Q; or
* g+k vanishes on P and f+k vanishes on Q.

Proof: if k vanishes on P, then g+k cannot vanish on P (g is nonzero there), so it vanishes on Q; since g vanishes on Q, k does too. If k does not vanish on P, f+k does not vanish on P, and hence vanishes on Q. Thus k does not vanish on Q (f is nonzero there); g+k does not vanish on Q and must vanish on P.

Choose x in P with g(x)=1 and y in Q with f(y)=1. In either alternative k(x)=k(y). If k(x)=0 only the first alternative is possible. By linear-functional separation of a vector from a subspace:
    x-y in T,
    P+Q subset T+span{x}.
Also f-g vanishes on T but not on x or y. Hence x,y are outside T, and their nonzero quotient images coincide. The images of P and Q in V/T are exactly the same one-dimensional space. Moreover f(x-y)=1 (over F2), so x-y is nonzero. The assertions hold for **every** simultaneous selector (v_i), not merely for a basis chosen to fit P,Q. This supplies a local pair obstruction to candidate-cycle-space families being irredundant covers. If some pair and simultaneous selector have unequal images, or either image has dimension other than one, that pair cannot have the stated private signings in a cover.

This proof uses only finite linear algebra and the earlier signed-split equivalence; it makes no occupancy hypothesis. It does not establish the root or a leading coefficient. No literature novelty is asserted for the auxiliary pair or conditional bound. The accompanying Lean module addresses perturbation and pair-span geometry; the dimension-count, graph trace specialization and full relative Hall application are mathematical arguments, not claimed kernel checked by that module.
