# Remove all exceptional steps in sufficiently large smooth-cubic grids by dilation

**Ordinary mathematical deduction from the preceding local rigidity and finite-witness-exception lemmas; independent review and full Lean formalization pending.** This removes the residual step exception from the large-grid local conclusion, not from the individual five-by-five stress identity. The unrestricted original Erdős 104 theorem remains open.

## Statement

Let E be any smooth real plane cubic in the dual projective plane, with a real flex as elliptic origin. Consider a full group-law grid

    A_i=A+iR, B_j=B+jR, D_k=-A-B-kR,
    0<=i,j<m, 0<=k<=2m-2.

Assume exactly the previous nondegeneracy hypotheses: the 4m-1 support labels have pairwise nonparallel nonzero real normals, every designated cell is a finite concurrence, and the m² cell points c_ij are pairwise distinct. Choose any of the two unit-normal signs at each label.

Then, for

    m >= 743207045785205,

there is a neighborhood of this full oriented unit-normal tuple in which every realization of all the prescribed triples by unit circles has a single common center. There are **no exceptional real smooth cubic parameters or elliptic steps** in this conditional local theorem. Its neighborhood is allowed to depend on the full arrangement and orientation.

## Proof

Write L=65372165 and B=11368860. The nonempty odd isotropic divisor case already follows for m>=L from large-smooth-cubic-grid-rigidity.md. For the empty odd-divisor case, use the flex and nonflex normal forms. The all-parameter small-step witness arguments in exceptional-flex-all-parameters.md and nonflex-residual-parabola-eliminated.md, combined with the degree-2128 sign product and the pole bound 5340, yield a set S_E of at most B complex steps per fixed cubic outside which every nondegenerate full grid of dimension at least L has the fixed-metric local coincidence conclusion. This set is a witness-exception set, not a set of proved metric-stress identities. We only use its finite cardinality.

The fixed sample chart in that construction causes no dependence on the actual grid: for a step outside S_E, its witness has nonzero A-family sign product in the sample chart. If an actual grid contains a label on that chart's zero divisor, choose a real linear chart H avoiding the finite list of actual and witness labels. Nonvanishing of all signed family sums is invariant under nonzero raw line rescaling (possibly changing the sign words), with a common nonzero kernel normalization on the witness. Choose a rank-18 minor nonzero there. Thus the same degree and fiber bounds apply in H. Similarities used for the normal forms preserve the coincidence property; changing elliptic origin by a translation does not change the increment R.

Put K=B+1=11368861. Distinctness of the original D labels implies that R has infinite order or finite order at least 2m-1. Since m>=K(L-1)+1 and L>=2, the K points R,2R,...,KR are distinct. At most B belong to S_E. Consequently some integer q with 1<=q<=K satisfies qR not in S_E. There is no arithmetic-density assumption about S_E, and no claim that R itself avoids it.

Take the coarse full grid of dimension L with labels

    A'_i=A_(qi), B'_j=B_(qj), D'_k=D_(qk).

All indices exist: q(L-1)<=K(L-1)<=m-1, and 2q(L-1)<=2m-2. It has step qR, and its L² cells are precisely original cells (qi,qj). Every original nondegeneracy hypothesis and the unit-normal signs restrict to this subgrid. In particular its label and cell distinctness do not depend on an estimate for the order of qR. The good-step local theorem applied to this fixed coarse grid provides a neighborhood of its restricted tuple in which all coarse-grid circles coincide.

It remains to pass coincidence back to the original dense stencil, since the coarse grid does not contain every support. This is not an inference from combinatorial connectivity alone. Suppose a sequence of full unit-circle realizations tends to the full oriented tuple while not all named centers coincide. As in the prior whole-grid proof, translate a reference center to zero, divide by the maximum center split rho>0, and pass to a subsequential limit W_e. Circumcenter continuity at each noncollinear triple gives rho->0. The exact normalized incidence equations show that W is a parallel redrawing of the **original** supports. The original consecutive nineteen-cell core homothety lemma in nonprojective-grid-metric-rigidity.md is independent of stress and of the step; apply it to each consecutive window. Overlap in two distinct original cells identifies their scales and translations. The full-grid propagation in large-smooth-cubic-grid-rigidity.md, Section 4, yields

    W_ij=U+sigma c_ij   for every original cell,

including the boundary cells, with sigma != 0 since the normalized centers include zero and a vector of norm one.

For all sufficiently late realizations the coarse tuple belongs to its fixed neighborhood; hence its centers, in particular the centers of original cells (0,0) and (q,0), are equal. Their translated and divided centers are equal as well, and so W_00=W_q0. But c_00 and c_q0 are distinct by hypothesis, contradicting sigma !=0. This proves the full-grid local conclusion by the sequential criterion for a neighborhood.

The exact arithmetic is

    K(L-1)+1 = 11368861*65372164+1 = 743207045785205.

The large threshold is intentionally conservative. This argument only needs one good coarse grid, not a nonzero-stress consecutive window of the original step.

## Scope and next mathematical obligation

This is a finite-exception elimination at the level of the full-grid local theorem, conditional on the previously derived ordinary-math ingredients. It covers torsion steps of sufficiently large order as well as infinite-order steps. It does not classify the individual exceptional steps, establish a uniform lower bound on the admissible neighborhood size, or force a smooth-cubic group-law arrangement from arbitrary dense circle data. No result for singular cubic grids is inferred from a smooth-cubic limit without additional uniform estimates. The unrestricted density-to-geometry/scale bridge remains the main gap. Independent review of the previous algebraic-geometric stress deductions and formalization are still required. No new Lean declaration, full-target checker acceptance, or submission is claimed.
