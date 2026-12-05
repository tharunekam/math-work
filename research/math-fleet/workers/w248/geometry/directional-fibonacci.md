# Individual signed directions obey a Fibonacci recurrence from rank five

Use the four original signed matrices and let c_a(d) be the number of elements of word distance d which admit a shortest spelling beginning with the fixed generator a. At every principal level and for each generator separately,

    c_a(d) ≤ c_a(d−1)+c_a(d−2)    for all d≥5.

At n=8 each of c_S and c_T has values 3,8,12 in ranks 2,3,4, so d=4 cannot be included universally. Together with the one-direction boundary count c_a(d−1)+c_a(d−2)≤g_(d−2), this gives c_a(d)≤g_(d−2). In particular, if D≥5 is terminal and e_a counts its right a-horizontal steps, then

    g_D−e_a ≤ min(2g_(D−1)/3, g_(D−2)).

This applies to S and T and their inverses at both even and odd levels, irrespective of the size or location of the axis cutoffs.

## Two kinds of missing continuation

Use the same projective quotient, designated initial letter, and canonical colex spelling as in exact-signed-directional-cutoff.md (math-work f3150b5e6e7390af311d4de4eac2c83c4c69b73d). Write C_r for the projective sector size and X_r,Y_r for the counts of its canonical words ending in a translation and in s, respectively. In particular C_r=X_r+Y_r. At r≥4 there is at most one assigned translation-ending child per parent: a translation-ending parent can continue using only that same translation, and an s-ending parent cannot continue canonically with the sign immediately before its s, by the braid. The preceding translation position lies strictly after the designated first letter. Every s-ending child comes from a translation-ending parent, and each offers only one s-step. Define

    u_r=C_(r−1)−X_r,            v_r=X_(r−1)−Y_r.

These are nonnegative for r≥4 and count missing canonical child slots of the indicated types. The exact projective Fibonacci deficit at d≥5 is

    C_(d−1)+C_(d−2)−C_d = u_d+v_d+u_(d−1).

In particular the projective bound already follows for an arbitrary quotient of the projective modular group. The same proof works for the sector of any fixed prescribed shortest prefix of length l≥1 at d≥l+4: the braid uses only letters after the prescribed prefix. This more general observation concerns the projective metric.

## The original signed marking

Write Δ_r=c_a(r)−2C_r. We must pay the positive part of Δ_d−Δ_(d−1)−Δ_(d−2) from twice the displayed projective deficit. The exact signed rotation formula and the two exceptional translation ranks are proved in the preceding note. Substituting in those formulas gives the following possibilities for d≥5. The two directions have independent lists, and their transition ranks may coincide.

* For a rotation, the positive part is at most four at d=A+2 when A<B, at most two at d=B+2 when A=B, and at most one at d=m+1 when A=B=m and n is even. It vanishes elsewhere. Indeed Δ_S is zero in the interior of the delay-two range; the initial delay-one spike is four, followed by entries at most two. If the delay-one region is empty, the last split rank can contribute two. At the even antipode the two surviving corrections are each one. Indexing starts at d−2≥3, so the multiplicity of the identity has no effect.
* For a translation, every correction is nonnegative. At d=B+1 there can be a new contribution of at most two. At d=B+2 with A=B the positive part is nonzero only when B<m and the outer neighbor has H_(B+1)=B+1; there it is at most two. Indeed otherwise the previous rank has already contributed the same one or two translation boundaries.

Every rotation transition has enough missing translation children at the current step. At the first delay-one transition the two distinct projective parents s t^(±A) have no translation child at rank d: their backward steps are inward and their forward steps are horizontal. Thus u_d≥2. At d=B+2 with A=B the parent s tᴮ loses both possible translation continuations by the neighboring height calculation in the preceding note, so u_d≥1. At the even antipode the only possible outward translation continuation of each of s t^(±(m−1)) leads to the same child; assigning its single canonical parent leaves at least one unfilled translation slot.

The first translation transition is paid by the pure sector parent tᴮ, whose backward step is inward and whose forward step is either horizontal or inward whenever the new correction is positive. Thus u_d≥1. At the remaining transition d=B+2, H_(B+1)=B+1, δ_(B+1)=0. Inspect the translation child slot of tᴮ at the preceding step. Its only eligible child is t^(B+1). If that slot was unused, u_(d−1)≥1. If it was used, the canonical word for t^(B+1) ends in a translation. This parent therefore has a rotation slot, but |t^(B+1)s|=H_(B+1)−1=B by the first/last rotation spelling available at delay zero. The slot is unfilled and v_d≥1. This covers both possibilities without imposing a tie-break between the two translation signs.

The signed recurrence follows. At n=2 the original six-cycle has no vertices of rank five. The opposite-direction statements follow either by the same sign-symmetric proof or by equality of the two oriented exit counts for a finite set. Signed complete sphere unimodality still requires comparisons across all registered ranks.
