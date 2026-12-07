# Completing the signed three-term layer over the pair and gap processes

At integer root t, for q∈ℚ_{>0} and w∈ℤ test whether tq+w lies in A, D=A−A, C=2A, U₃=3A, U₁=2A−A, or U₋₁=A−2A. For differences observe only positive physical labels (fixed w never affects eventual positivity beyond a bounded set of roots). The subscript on U is the number of plus signs minus the number of minus signs. A is ordinary B₃ in the nonnegative integers. Use the same multiplicative Følner sampling on integer roots as in *ShiftedGapPairSumProcesses.md*.

The unary layer has limiting law identically zero. The pair and gap layers satisfy the two relations with their old zero-coordinate fibres from the linked theorem. The only further conditions needed on the three ternary layers for universal realizability are the following inclusions, for every fixed site a∈A:

| Prescribing (q,v) in this lower layer | Forces these ternary observations |
|---|---|
| Positive difference D | (q,v+a) in U₁ and (q,v−a) in U₋₁ |
| Pair sum C | (q,v+a) in U₃ and (q,v−a) in U₁ |

Necessity of each implication holds pointwise simply by adding or subtracting the old site. The zero unary layer follows from the Sidon O(√M) bound in an arbitrary M-term arithmetic progression, then the multiplicative averaging argument. The lower-layer exclusions are proved separately. [ShiftedGapPairSumProcesses.md](ShiftedGapPairSumProcesses.md)

For any finite chosen lists of offsets and a fixed finite initial B₃ row F, there exists one infinite row extending F which realizes every invariant law allowed by the lower restrictions with F's fixed ledger and by the table with a∈F on the tested lists. It has no additional site on any relevant finite nonnegative difference of offsets that could newly trigger such an implication. One may also form a single universal row for all offsets with its own final set A and its own final old ledger. These claims assert existence of universal rows, not that every particular fixed row attains all compatible laws.

## Why every unforced ternary bit is free

To realize a finite configuration, clear rational denominators and use the common large scale L from the lower construction. Realize each required positive lower value with its independent pair of new sites. If a requested ternary bit is already forced by one of these pairs and an actual old site, use that representation. Otherwise create a fresh independent group of three sites carrying only the chosen signed relation

    signed sum = Lq+w,

with exactly the indicated type (three plus, two plus and one minus, or one plus and two minus). Reject at the outset any pattern specifying an absent ternary bit that is forced by an affirmative lower bit and an existing old site. If arbitrary unary negative bits were explicitly requested, preserve them as fixed numerical site vetoes.

Two free site variables per triple group, with the third solved from the signed relation, give a full affine plane of assignments. In a formal linear identity, vanishing of those two independent variable coefficients forces every residual occurrence of that group to consist of complete signed copies of its three-term relation. This is the same coefficient argument as for general signed forms. [SignedFormStationaryThresholds.md](SignedFormStationaryThresholds.md)

An ordinary B₃ collision has six signed site positions. If no complete ternary group occurs, the earlier two-layer proof applies. If one occurs, the remaining three positions can include:

* a second complete ternary group, in which case total signed site count, L coefficient and constant term force the same type, same label and same offset, so the identical copies cancel;
* one complete pair group and one old site, in which case the required coefficient sign is positive on the observed label and the slot counts give exactly one of the four table entries; a separate unforced ternary group was created only when no such match existed;
* only old sites or cancelling occurrences, which cannot absorb the nonzero L coefficient.

A separate ternary group therefore cannot introduce an unforced B₃ identity. The same three-position check characterizes newly observable target labels: a formally identical signed representation of a tested large ternary value is either its designated complete triple or one designated lower pair padded with a single old site. A cancellation leaving one old site has no leading L coefficient. A triple group cannot affect numerical tests involving only one or two sites. Potential fresh representations of a fixed old veto have nonzero coefficients on a free tag or on L, unless the representation reduces to old sites by cancelling identical terms. Padding such a cancellation restores the same sign counts using any old site.

None of the remaining finitely many nonidentity equations needs to hold on an integer assignment. For ℕ use any positive open box in the free coordinates for which each solved coordinate stays positive, scale up with L, and avoid the finitely many affine hyperplanes. A prescribed host H of lower density δ>1/2 is also sufficient. For a three-plus group choose the first site in H∩[1,εLq] above all old coordinates, with ε fixed small; the two remaining sites must sum to a growing positive integer and have at least (2δ−1−o(1)) times that integer many ordered choices. For two-plus one-minus choose the negative site first in that same growing interval, then split the resulting positive sum. For one-plus two-minus select one negative site first; the other negative site and the positive site differ by a fixed prescribed shift, and arbitrarily many such pairs occur in H after fixing the first choice and L. Each step can avoid finitely many forbidden values. More explicitly separate equations with zero coefficient on the final free coordinate from the rest: select the first coordinate avoiding the finitely many constraints independent of the last one, and then the last avoiding its forbidden values. The same finite hyperplane argument works over the product of packets. Distinctness and arbitrary lower thresholds on newly assigned sites can be included in the selection.

## Permanent tests and invariant laws

Maintain the original fixed missing anchors for lower-layer gap and pair interactions. Also forbid each absent nonnegative site a which, if added later, would force a specified missing ternary bit from a present lower bit in the same installed pattern. This is a finite set of literal site vetoes computed from the offset differences in the four table entries. Permanently protect every negative numerical ternary observation. In an ordinary greedy fill with m assigned sites, a genuinely new violation of one such three-position veto determines the proposed site from at most two old sites and a bounded integer coefficient. A coefficient zero would cancel and give an old representation already. Thus v vetoes cost O(v(m+1)²) further exclusions. Delaying each installation until its cumulative reservation and veto sizes are smaller than the greedy count keeps the usual O(m^5) total and gives A(x)≫x^(1/5) throughout.

For all integer offsets at once, enumerate finite patterns repeatedly and skip those already prohibited by the current old sites or by the current lower anchor ledger. For accepted patterns protect the specific absent anchors and sites that could invalidate them later. Every finite pattern compatible with this final row's actual fixed data was acceptable at every earlier visit when testing those data; it therefore recurs indefinitely. The disjoint-box sampling argument realizes every compatible invariant law on the full six-coordinate observation. For a fixed finite family of offsets, protect all their absent relevant old anchor/site values relative to F from the start. [StationaryMultiplicativeGapLaws.md](StationaryMultiplicativeGapLaws.md)

This completion concerns the local distribution of the full exact signed spectra under multiplicative averaging. The realizing rows have a positive all-scale fifth-root lower bound, and the unrestricted cubic-normalized counting question remains open.
