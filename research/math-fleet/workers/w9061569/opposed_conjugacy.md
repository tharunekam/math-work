# Opposed-reflection boundary: algebraic conjugacy rigidity and uniform energy-tail control

Partial research for Erdos552.erdos_552.parts.ii. The previous opposed-reflections and raw-quartic milestones are inherited, not replayed. This note uses their path decomposition and graph raw-energy bound, as well as the earlier outlier-safe shifted-square norm theorem.

## 1. Statement

For any sequence of actual simple C4-free graphs of minimum degree at least d, with d tending to infinity and N=d^2+floor(d/2)+eta (eta in {0,1}), write

- q_d = max(S_+,S_-)/N, where S_+,S_- count unmatched nonprincipal eigenvalue copies for x -> -1-x and x -> 1-x;
- alpha_d = mean degree minus d;
- h = sqrt(d), r_d = dist(h,Z);
- i_d = fraction (relative to N) of nonprincipal integral eigenvalues;
- s_d = fraction of nonprincipal eigenvalues in nonlinear irreducible integer characteristic-polynomial factors whose roots all have the same strict sign;
- u_{M,d} = fraction of nonprincipal eigenvalues in nonlinear irreducible factors of degree at most fixed M with unequal numbers of positive and negative roots;
- o_{M,d} = fraction in odd-degree irreducible factors of degree at most M, excluding integral roots.

Zero is a linear factor. A nonzero irreducible factor of degree >=2 has no zero root. All roots of characteristic factors are real. Multiplicities are counted throughout; the Perron copy is removed once. Set k(r)=4 min(r,1/2-r)^2 and lambda_M(r)=min_{1<=a<=M} dist(2 a r,Z).

Pass to a convergent subsequence of the bounded parameters, with limits q,alpha,r,i,s,u_M,o_M. Define g=10(q-9/20)-2alpha, which is nonnegative by the preceding opposed path bound. We prove

    k(r) i + lambda_M(r)^2 u_M/M^2 <= g,                 (A)
    (8/5-4r(1-r)) s <= 4 sqrt(g)+(10/3) g.                (B)

In addition at r=1/4,

    i/4 + o_M/(4 M^2) <= g.                              (C)

Thus approaching q=9/20 forces alpha->0, and the raw spectral energy becomes uniformly integrable above threshold four. At any interior residue r, all but o(N) nonprincipal eigenvalues then belong to mixed-sign nonlinear factors. At r=1/4, the fraction in bounded-degree odd factors tends to zero; for any irrational residue r, the fraction in bounded-degree factors with nonzero sign imbalance tends to zero. The latter conclusion requires fixed M; it does NOT exclude odd irreducible degrees tending to infinity.

The boundary also forces the limiting empirical distribution of |mu|-h to have masses 7/20 at each of -1/2,+1/2 and 1/10 at each of -1,0,+1. Each adjacency sign carries exactly half of every mass. These distributions are necessary conditions, not graph realizations.

## 2. Finite path deficit and the half-lattice

Use maximum matchings of labelled eigenvalue copies under the two opposed reflections. For a finite retained multiset X with |x|>2, the preceding argument gives disjoint alternating paths. A path of k vertices has magnitudes a,a+1,...,a+k-1 (in increasing order) and alternating signs. Let delta be its mean magnitude minus h. With n=|X|, write

    E=4 sum_X (|x|-h)^2,
    D=E-6n+5(S_++S_-).

For each path the energy and the deficit are exactly

    E_path = k(k^2-1)/3 + 4k delta^2,
    D_path = B(k)+4k delta^2,
    B(k) = (k-2)(k-3)(k+5)/3.

Here B(k)>=0 for integer k>=1, with equality only at k=2,3. Every magnitude offset |x|-h equals delta plus a half-integer. Hence if e(x)=dist(|x|-h,(1/2)Z),

    4 sum_X e(x)^2 <= 4 sum_paths k delta^2 <= D.        (1)

This is valid at all path lengths, not just the sharp lengths. An integral x has e(x)=dist(h,(1/2)Z). Its contribution to (1) is exactly k(r). This improves the earlier opposed-reflection estimate at interior square-root residues even without a low-energy assumption.

## 3. Trace debit for an irreducible factor

Consider any whole retained irreducible factor of degree m<=M, with real roots x_j and sign imbalance a=sum_j sign(x_j). The sum of roots is an integer tau by monicity and integral coefficients. Write

    |x_j|-h = t_j/2 + epsilon_j,

where t_j is an integer chosen nearest on the half-lattice and |epsilon_j|=e(x_j). Then

    2 a h + sum_j sign(x_j)t_j + 2 sum_j sign(x_j)epsilon_j = 2 tau.

Thus g_a=dist(2 a h,Z) <= 2 |sum_j sign(x_j)epsilon_j|. Cauchy gives

    g_a^2 <= 4m sum_j e(x_j)^2,
    g_a^2 m <= 4 M^2 sum_j e(x_j)^2.                    (2)

When a!=0, g_a>=lambda_M(r_d), since integer translations and negation of h preserve the distance to integers. At h with residue tending to 1/4, for every odd a of bounded magnitude, g_a tends to 1/2. In particular every odd-degree nonzero factor has odd a. Sum (2) over complete factors, including their multiplicities, and add the debit for integral roots from (1); they are disjoint sets. If a factor of degree at most M has even one removed root, discard all copies of that factor only to the extent of the removed copies (equivalently partition into complete copies first). At most M times the removed root count is lost, including the factor copy containing the principal root. This is negligible below. No restriction on degrees of other factors is needed. In a large factor a may be large, so this argument cannot assert a gap uniform in all M.

## 4. Tail bound above raw energy four

For k=1 or k>=4 call a path bad; for k=2,3 call it good. For bad paths

    E_path <= (10/3) D_path.

For k=1 this is immediate. For k>=4 it follows from
  10 B(k)-3 k(k^2-1)/3 = (k-4)(7k^2+28k-75)/3 >=0.
For good paths every offset is delta+b with |b|<=1, so

    (4(delta+b)^2-4)_+ <= 8|delta|+4delta^2.

Let D_g,D_b be the sums of path deficits for the two types. Summing and applying Cauchy, using D_g=4 sum_good k delta^2, proves the finite inequality

    H_4^E := sum_X (4(|x|-h)^2-4)_+
        <= 4 sqrt(n D_g)+D_g+(10/3)D_b.                (3)

In particular H_4^E<=4 sqrt(n D)+(10/3)D. This charges long paths as well as center deviations. It is not legitimate to infer this tail statement solely from convergence of the empirical distribution.

## 5. Transfer including energy of discarded roots

The actual graph estimates are from the preceding opposed-reflections proof (or directly from the exact C4-free fourth trace). All degrees lie in [d,d+1] for large d, and for nonprincipal roots |mu|=O(sqrt(d)). The raw energy f_mu=(d-mu^2)^2/d satisfies

    F := sum_nonprincipal f_mu <= N(3/2-2alpha_d+O(1/d)).
    sum_nonprincipal (|mu|-h)^2 = O(N).

Discard roots with ||mu|-h|>sqrt(h). There are O(N/h) removed copies, and for large d the retained roots have |mu|>2. On retained roots f_mu = 4(|mu|-h)^2 (1+O(h^(-1/2))), so the total absolute comparison error is o(N). This gives an o(N) difference for their positive-part excess above four as well. Removal changes each reflection unmatched count by at most one per copy, because the matching is maximum and self-fixed roots are among removed copies. Thus n=N-o(N) and the retained counts differ by o(N) from S_+,S_- of the original nonprincipal multiset.

Let O=sum_discarded f_mu, retaining its entire cost. Then

    (D+O)/N <= 3/2-2alpha_d-6+5(S_++S_-)/N+o(1)
            <= 10(q_d-9/20)-2alpha_d+o(1).              (4)

In particular we do not assume the discarded energy is small merely because there are few roots. At the boundary (4) actually proves O=o(N), a necessary uniform integrability assertion. Combining (1), (2), (4) gives (A) and (C). Combining (3), (4) gives

    limsup (1/N) sum_nonprincipal (f_mu-4)_+
      <= 4 sqrt(g)+(10/3)g.                             (5)

For (5), charge the discarded positive part by O and use
4 sqrt(n D_g)+D_g+(10/3)D_b+O <=
4 sqrt(N(D+O))+(10/3)(D+O).
No higher-moment bound or regularity assumption is used.

The earlier shifted-square norm proof (33b934068e099651faa1c38586ea03053d6a6347) supplies, for all same-sign nonlinear roots S including arbitrary degrees, the outlier-safe raw-energy cost

    liminf (1/N) sum_{mu in S} f_mu >= (28/5-4r(1-r)) s.

On the other hand that partial sum is at most 4|S|+sum_all(f_mu-4)_+. Equation (5) proves (B). At g=0, since 8/5-4r(1-r)>=3/5>0, s=0; for 0<r<1/2, k(r)>0 implies i=0. Hence the mixed-sign nonlinear fraction tends to one. At irrational r, lambda_M(r)>0 for each fixed M, yielding bounded-degree sign balance. In particular there exist infinite integer-degree sequences with any such limiting residue: take d=k^2+floor(2rk) as k tends to infinity. This is a restriction on witnesses along these degree sequences, not a proof they are forbidden.

## 6. Exact limiting mass at the opposed boundary

Suppose q_d tends to 9/20. The previous energy budget or (4) forces alpha_d->0, D=o(N), O=o(N), and each normalized unmatched count tends to 9/20 (their sum must tend to 9/10). For bad path lengths, k<= (2/3) B(k) (at k=1 and k>=4; the inequality follows by substitution, or by the previous bad-energy estimate for large k). Thus bad paths contain o(N) roots. For good paths sum k delta^2=o(N). Write P2,P3 for their counts divided by N. Because n/N->1 and number of components is (S_++S_-)/2, P2->7/20 and P3->1/10 from 2P2+3P3->1 and P2+P3->9/20.

A length-two path with one orientation has both unmatched incidences of one reflection, and the other orientation has both incidences of the other. Length-three paths contribute one unmatched incidence of each. As both normalized unmatched counts are equal in the limit, each length-two orientation has limiting count 7/40. For the length-three orientations use tr(A)=0: if B is the signed nonprincipal root count, then h B+sum sign(mu)(|mu|-h)=-lambda, up to the harmless zero-root convention. The signed deviation sum is O(N) by Cauchy, lambda=O(d), so B=o(N). Deleting o(N) roots does not change this. Length-two paths have zero imbalance; length-three paths have imbalance +1 or -1. Therefore each length-three orientation has limiting count 1/20. In each good path the center deviation tends to zero in mean square. These facts imply the asserted limiting signed offset mass. The raw energy distribution is mass 1/10 at zero, 7/10 at one, and 1/5 at four. Tail (5) shows in addition that there is no hidden excess energy in discarded roots at the boundary.

For clarity, none of these conclusions forces q_d to approach 9/20 for unrestricted spectra; graphs with larger q may evade them. No full forbidden-order or novelty claim is made. The finite arithmetic/sum companion is OpposedConjugacy.lean, and the exact audit distinguishes rational profiles, synthetic irreducible cubics, and actual graph controls. The graph and asymptotic transfer remain mathematical, not end-to-end Lean formalized.
