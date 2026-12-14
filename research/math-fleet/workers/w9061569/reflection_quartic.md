# A square-root-scale strict correction to the nearest-band reflection bound

G26 W9061569. Based on f3dbfae13280eb86bca231917cf7ccfe266cddf4, after the triangle-sensitive stability theorem and stock-planner renewal. This is an unconditional finite-scale necessary condition for actual regular and irregular graph sequences, not the Ramsey root.

## Raw quartic path energy (no large-outlier truncation)

Let h=sqrt(d) and f(x)=(d-x^2)^2/d. Consider the full nonprincipal multiset M of n=N-1 adjacency roots, with maximum exact matchings under R0(x)=-x and R1(x)=-1-x. Let S0,S1 be unmatched counts, B=sum_{x in M} sign(x) (zero contributes 0). For each fixed 0<c<2/3, for all sufficiently large d in any fixed nearest-band graph sequence,

    sum_M f(x) >= 4n-4S0-6S1+c|B|-C n/d.          (1)

The constant C is absolute; the sufficiently-large threshold may depend on c. This is stronger than the previous central bound with o(N) error because it retains a signed-count term of size N/sqrt(d) and has only O(N/d) loss.

First remove all |x|<=1; retain the other roots and rematch. The union is a disjoint union of alternating paths, as in reflection_paths.md. The positive magnitudes on a path of k roots have mean t and centered offsets z_i, with moments v=mean z_i², m=mean z_i³, w=mean z_i⁴. For actual nearest-band graphs the nonprincipal magnitude is <=2h for sufficiently large d, from A²=J+diag(g-1)-L and the row bound on L; hence 0<=t<=2h. The exact raw quartic expansion is

    d * mean f = (t²-h²+3v)² + 4h²v + w - 9v² + 4tm.  (2)

For even paths the magnitude multiset is symmetric around its mean, so m=0. Thus mean f >=4v-9v²/d. For odd paths mean f >=4v-9v²/d-8|m|/h. All paths of size k<=14 have |z_i|<=14, v<=14², |m|<=14³. This uniform bounded-length estimate holds for any mean t in the indicated range, including spectral outliers far from h.

The old central support for the centered deviation energy 4kv is >=4k-4s0-6s1, with extra gap >=2/3 for each odd path: for odd k>=3 this is the v_odd=l(l+1)/(2l+1) term in the earlier path minimum (notation v_odd is a total energy contribution, not the variance v here), and for k=1 the gap is six. Therefore every bounded even path obeys (1) componentwise with error C k/d, C=9*14^4. For bounded odd paths, the total correction 9k*14^4/d+8k*14³/h tends to zero uniformly (k<=14), so for sufficiently large d the extra gap pays c times its absolute sign count, which is one. We may still use the same common C k/d error.

For long paths k>=15, raw f(x)=(|x|-h)^2(1+|x|/h)^2 >= (|x|-h)^2, so the earlier cubic variance lower bound gives total raw energy at least k(k²-4)/48 >=4k+2/3. This pays the central support and the c times absolute sign count (zero for even, one for odd), without any error term. Summing over paths and using triangle inequality for the signed count proves the retained version of (1).

If a roots were removed, each unmatched count on the retained list is at most S_i+a, by restricting any maximum matching of the full list. The sign count changes by at most a. The RHS of (1) for the retained list is therefore at least the full-list RHS minus (14+c)a. Each deleted root pays f>= (d-1)^2/d >=15 for d>=17. Since c<2/3, this absorbs the entire deletion cost. No other roots are discarded. This proves (1).

## Consequence for actual graphs

At N=d²+floor(d/2)+eta, eta in {0,1}, set q_d=max(S0,S1)/N, alpha_d=mean degree surplus, and rho_d=tr(A³)/(Nd). The actual graph raw budget (reflection_paths.md) gives mean raw energy <=3/2-2alpha_d+O(1/d). Thus (1) implies

    q_d >= 1/4 + alpha_d/5 + c|B|/(10N) - O(1/d).     (3)

For any subsequence with q_d tending to 1/4, reflection_triangles.md proves alpha_d→0, rho_d→1/2 and Z/N→-1/4, where Z=sum sign(x)(|x|-h). The exact trace relation hB+Z=-lambda and lambda/N→0 show

    h B/N → 1/4.

It follows from (3), alpha_d>=0, that along such a subsequence liminf h(q_d-1/4)>=c/40. For a general sequence, any subsequence with h(q_d-1/4) bounded above has q_d→1/4, using the previous liminf q_d>=1/4. If no such subsequence exists the next bound is automatic. Finally c can be arbitrarily close to 2/3. We obtain the unconditional strict asymptotic correction

    liminf sqrt(d) * ( max(S0,S1)/N - 1/4 ) >= 1/60.

This applies to all actual C4-free min-degree graph sequences at the two nearest Ramsey orders. It is a square-root-scale correction, not a constant-density improvement. The previous abstract sharp algebraic eight-root family remains a valid control for raw energy alone; it lacks the graph's exact trace balance.

No universal forbidden-order theorem follows: spectra with larger unmatched fractions are still possible by these necessary conditions. This is not a claim of new external novelty or a canonical prize proof. Lean checks the scalar quartic identities/bounds, long-path and deleted-root debits, and finite graph budget transfer. The alternating paths, spectral and asymptotic arguments above remain mathematical.
