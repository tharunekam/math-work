# Chord-local transverse residual and global cut-rank obstruction

2026-12-11 UTC; w57 generation 3; run w57-erdos99-20261205. Written conditional geometry, not an unrestricted proof. Inputs: SIGNED-PURE-CUT-ACCELERATION.md and POINTED-TRACK-ACCELERATION.md, including their minimal original-coordinate full-cardinality P-core and component-slack reduction. This note treats mixed angular families simultaneously, without adding the budgets of separate families (which would double-count chords).

## 1. Chord-local test

Let H be the minimal P-core, D>1. Take r nontrivial pure cuts with pairwise disjoint crossing unit-edge sets, orient each cut's unit vector u_j, let v_j=J u_j, and put chi_j=1 on the target side. Assume the pointed mass property (P) for each cut: every nonnegative combination of consistently oriented crossing diameter vectors has norm at least half the sum of its weights. The previous normal-cone proof establishes this for actual exterior pure tracks; crossing unit-edge sets must still be disjoint. No nesting, common reference angle, or longitudinal sign assumption is needed here.

Let E be the nonempty set of original unordered diameter pairs crossing at least one chosen cut, oriented arbitrarily. Write k=|E|, w_e for its vector, s_ej=chi_j(y)-chi_j(x), J_e={j:s_ej != 0}, and define real rows on J_e

    p_ej = s_ej (w_e/D) dot v_j,
    q_ej = s_ej (Jw_e/D) dot v_j.

For cut amplitudes a, relative velocity Delta_e=sum_j s_ej a_j v_j has coordinates p_e dot a, q_e dot a in the chord frame. Set

    rho_e = min_{c in R} sum_{j in J_e} (q_ej-c p_ej)^2.

Explicitly, if P_e=sum p_ej^2>0, then rho_e=Q_e-M_e^2/P_e, where Q_e=sum q_ej^2, M_e=sum p_ej q_ej. If P_e=0, rho_e=Q_e=|J_e|. Call a chord bad if rho_e>=1/2. For all bad chords impose the extra linear equation q_e dot a=0. For all chords impose p_e dot a<=0. Let B denote the matrix of those extra rows, with zeros outside J_e, and h=rank(B).

**Claim:** These equations and inequalities imply a=0. Consequently

    r <= k + h - 1 <= k + #bad - 1.

Proof: For a nonzero solution, retain only cuts with nonzero amplitudes, and partition H by their membership bit vectors. Distinct cells have no unchanged crossing unit pair. Internal pairs are unchanged by cell translations. For each retained cut choose a second-order vector b_j, to be specified, and displace each site by sum_j chi_j(x)(t a_j v_j+t^2 b_j). Crossing unit squared distances have coefficient a_j^2+2 u_j dot b_j at t^2, since exactly one cut crosses each unit pair. First-order negative diameter rows shorten automatically. For a neutral crossing chord p_e dot a=0, the second-order coefficient is |Delta_e|^2+2 w_e dot sum_j s_ej b_j.

If e is bad, Delta_e=0 by the two equations. If good, for a minimizing c,
    |Delta_e|^2 = (q_e dot a)^2 = ((q_e-c p_e) dot a)^2
                 <= rho_e sum_{j in J_e} a_j^2.
This uses the full original row; zero amplitudes cause no problem. Since finitely many chords are present, there exists c_*<1/2, c_*>=0 bounding all these coefficients (take max of zero and the good residuals). Every neutral crossing chord has strictly smaller velocity energy than half its incidence energy, since each crosses a retained cut.

If strict positive contact and strict negative neutral diameter second-order coefficients are infeasible, the finite strict affine alternative supplies nonnegative mu_j, lambda_e, not all zero, with
    mu_j u_j = sum_e lambda_e s_ej w_e,
    sum_j mu_j a_j^2 <= sum_e lambda_e |Delta_e|^2.
The right-hand vectors in the first identity are consistently oriented across cut j, so (P) gives mu_j >= (1/2) sum_{e:j in J_e} lambda_e. Some lambda_e is positive, since otherwise all mu_j=0. Such a chord crosses a retained cut, so the weighted incidence energy is positive. Summing the chord-local estimates contradicts the second identity. Therefore strict accelerations exist. For sufficiently small t>0 all crossing active distances have strict slack, and inactive distances stay strict by finiteness. The previous full-cardinality P-core reduction then gives a strictly smaller full-cardinality diameter or a proper original-coordinate P-subcore. Both contradict the hypotheses.

The subspace ker B has dimension r-h. If positive, the k linear rows must positively span its dual: with fewer than d rows use a nonzero kernel, and with exactly d either use a kernel or solve all row values -1. Thus k>=r-h+1. If d=0, the same inequality holds because k>=1. The rank bound uses actual original diameter pairs, not distinct quotient arcs. In fact k can be replaced by the count of rows nonzero on ker B when d>0.

## 2. Explicit local criterion and mixed-family accounting

For P_e>0, Lagrange's identity gives

    rho_e = [sum_{i<j in J_e} (p_ei q_ej-p_ej q_ei)^2]/P_e
          = [sum_{i<j in J_e} sin^2(theta_i-theta_j)]/P_e,

where theta_j is any angle of v_j. Signs of incidence cancel after squaring, and independent reversal of any cut changes neither the residual nor the dimension bound. The identity follows by expanding P_e Q_e-M_e^2 and grouping the two off-diagonal terms for each unordered pair.

For a chord crossing m_e cuts whose unoriented tangents have pairwise angular distance at most delta_e<=pi/2, if P_e>=m_e beta_e^2 with beta_e>0, then

    rho_e <= (m_e-1) sin^2(delta_e)/(2 beta_e^2).

Thus it is good whenever (m_e-1) sin^2(delta_e)<beta_e^2. A one-cut chord is automatically good unless its tangent is exactly perpendicular to that diameter. This criterion is chord-local: a globally wide collection may have many good rows if each diameter sees only one narrow cluster or only a few well-aligned cuts. In a partition into narrow angular families, all mixed-family chords can be charged at most one additional row each, and single-family chords need only be charged if their own residual is bad. In particular, for ANY subfamily of cuts U, r(U)+1 <= |E(U)| + #bad(U) (when nonempty), with residuals recomputed on the subfamily. This avoids summing separate family inequalities over overlapping diameter sets. It remains to bound the mixed or bad incidence geometrically; the formula alone does not imply such a bound.

For example, if all crossing tangent angles lie within delta of one reference, and every nonaxial chord satisfies |w_e dot v_j|/D>=beta for its incident cuts, then with r_e<=r the good criterion is (r-1)sin^2(delta)<beta^2. Unlike a global reference threshold, the exact residual can certify good rows even when individual projections vanish. The new theorem does not require that an actual triangle-free optimizer have such a collection.

## 3. Independent direction-free terminal rank

For the same cuts, form the finite undirected diameter graph on their endpoints, with E as its edges, V vertices and c connected components. Its vector-valued coboundary space W, consisting of tuples (z_y-z_x)_e for arbitrary endpoint velocities z, has dimension 2(|V|-c): the kernel consists of one constant vector per component.

The cut-velocity map T:a -> (Delta_e)_e has image in W. It is injective by section 1 (T a=0 satisfies every inequality and every extra equation). If r=dim W, T is surjective. Then the tuple (-w_e)_e lies in its image (take z_x=-x). For its preimage a, all diameter first-order variations are strictly negative, and there is a nonzero amplitude since E is nonempty. Taking the same partition on its nonzero cuts and b_j=0 strictly lengthens all crossing contacts at order t^2 and strictly shortens all crossing diameters at order t. The P-core reduction again contradicts minimality. Therefore

    r <= 2(|V|-c)-1 <= 2k-1.

This gives a second budget on every nonempty subfamily, independent of angular distribution and without a separate counting argument for mixed rows. In particular a shared small terminal graph cannot support arbitrarily many pure cuts. For a connected diameter graph with many edges the vertex-count version is stronger than counting edges twice. It does not assert that all original diameter edges are used or that r>2(|V|-c)-1 actually occurs.

## Scope and next obligation

Both results are conditional written proofs, relying on pointedness and original full-cardinality P-core reduction. The scalar residual helper candidate is separate from the geometry. No new minimizer is substituted for the original universal target. No matching exclusion, exact triangle, or full Lean proof is claimed. Seek incidence bounds across two near-rhombic angular classes; classify or bound mixed rows by their endpoint ordering, and separately handle off-core matching sites. A large matching in the original packing does not automatically yield disjoint pure exterior cuts, and no such extraction is assumed.
