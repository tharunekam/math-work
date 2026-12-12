# Mixed stable-family coarse moment cancellation

2026-12-12 UTC; w57 generation 3; run w57-erdos99-20261205. Conditional written mathematics, not Lean-verified. Inputs: OBLIQUE-STRESS-RESIDUAL.md and OBLIQUE-WEIGHT-TAIL.md at the worker head 0896c310f0d83af03e50deb691d188ee6cbc16ed. Uses the same minimal original-coordinate full-cardinality P-core; no new minimizer or exact-triangle claim.

## Theorem

Partition a nonempty selected family of r pure exterior cuts with pairwise disjoint crossing contact-edge sets into m nonempty families F_f. Within each family assume the stable nested coherent order, terminal presence and reference normal order of OBLIQUE-WEIGHT-TAIL. Each family has reference tangent v_f and |v_j-v_f| <= C/D (after coherent orientations); distinct families may have unrelated reference directions. Let r_f be its cut count, E the set of actual original unordered diameter chords meeting any selected cut, and k=|E|. Use each cut's bisector-scaled oblique covector and positive weights d_ej as in the prior notes. Orient each diameter once; signs s_ej handle all family orientations.

Choose 2<=B<=D, and call a chord axial if it meets any family f with |w_e dot v_f|<B. Denote this set by A. For every nonaxial e choose a pivot f(e) among the families it meets, independently per chord. For each nonpivot family f it meets impose the *coarse moment* equation

    M_ef(a) = sum_{j in F_f} s_ej a_j = 0.

For axial chords impose q_e dot a=0 as before. Let h_f be the rank of the coarse-moment rows assigned to family f (none if no such rows). If

    (C^2/B^2) [m(12+6 log(B/2))+4r/B] < 1,

then

    r <= k + |A| + sum_f h_f - 1.                       (1)

The actual rank of the combined axial and moment equations may replace |A|+sum h_f. In particular the same nonpivot equation can serve arbitrarily many chords, rather than charging each mixed chord separately. This criterion is useful only when the band-incidence ranks are small; no claim of unconditional improvement over one extra row per bad chord.

## Proof of the analytic estimate

Use the chord frame p_ej=s_ej (w_e/D) dot v_j and q_ej=s_ej (Jw_e/D) dot v_j from OBLIQUE-STRESS-RESIDUAL. For a nonaxial chord e put p_f=(w_e/D) dot v_f, q_f=(Jw_e/D) dot v_f, and c=q_{f(e)}/p_{f(e)}. The pivot constant q_{f(e)}-c p_{f(e)} is zero. For a in the common equation subspace K with p_e dot a=0, all nonpivot coarse constants also cancel, giving

    q_e dot a
      = sum_f sum_{j in F_f intersect J_e}
          s_ej [(Jw_e/D-c w_e/D) dot (v_j-v_f)] a_j.

The norm of Jw_e/D-c w_e/D equals sqrt(1+c^2)=1/|p_{f(e)}|<=D/B, so the absolute coefficient in brackets is <=C/B. Weighted Cauchy bounds the squared transverse velocity by

    (q_e dot a)^2 <= (C^2/B^2) [sum_{j in J_e} 1/d_ej]
                                    [sum_{j in J_e} d_ej a_j^2].

Each intersected family is nonaxial for this chord. Reorient the chord coherently for that family if necessary; the weights and absolute reference projections are unchanged. The preceding family-local small-weight tail with T0=B/4 gives sum_{j in J_e intersect F_f}1/d_ej <=12+6 log(B/2)+4r_f/B. Sum only over intersected families, then bound by all m families and r cuts. Thus the exact adaptive subspace residual R_e(K) is strictly below one. For e in A the imposed transverse equation makes R_e(K)=0. Apply the established weighted acceleration obstruction with codim K<=|A|+sum h_f. Inactive cuts and diameters are treated by that theorem; no assumption of first-order strictness on all chords is used.

For fixed m,C choose

    B=max(2,(16 C^2 r)^(1/3),2C sqrt(m(12+6 log(D/2)))).

If B<=D, the bracket estimate is <=1/2. By the original oriented diameter-vector separation, at most pi B+1 unordered diameter chords can have |w dot v_f|<B for any f (orient toward the reference normal and use the interval length 2 arcsin(B/D), including B=D by the same upper bound). Hence |A|<=m(pi B+1). For r=Theta(D) and fixed m,C the axial cost is O(D^(1/3)). The new mixed-family cost is the rank of the coarse incidence rows, not automatically the number of mixed chords.

## Exact coarse rank formula

For each family f label its bands 0,...,r_f in coherent nested order. Define the graph G_f with all these labels as vertices; include an undirected edge between the two bands of each nonaxial chord assigned a nonpivot equation in f. Multiple chords with the same pair contribute just one edge. There are no loops because the chord meets f. For any a define cumulative potentials x_0=0 and x_i=sum_{j<=i}a_j in this family. The signed moment of a chord from band i to band l is x_l-x_i; thus the equation subspace identifies potentials in each component. Since x_0 is fixed, its dimension is c_f-1 where c_f is the number of connected components, including isolated vertices. The prefix-sum map is a linear bijection, so

    h_f = r_f+1-c_f.

This is also a proof of the rank formula without relying on oriented incidence rank conventions. It gives an explicit, finite pivot optimization: minimize sum_f(r_f+1-c_f) over the choices f(e). For two families, pivot always in the first when it is met, otherwise in the second. Then the only coarse graph is the second family's graph of mixed nonaxial chords. Reversing the choice gives the first family's graph instead, so one may take the smaller of their two ranks. For example, if all mixed chords have identical endpoints in band labels in one family, the overhead from these chords is just one even when their original geometric endpoints are different. This is an algebraic illustration, not a claimed geometric realization.

## Remaining obligation

The stable family assumptions and the previous conditional deformation theorem remain essential. The rank of the mixed coarse graphs has not been bounded on arbitrary original triangle-free global optimizers, nor is a sufficiently large collection of pure tracks extracted from the quantitative matching. Off-core sites are not covered. The unrestricted Erdős 99 root remains open. This theorem is written mathematics, not a native proof claim.
