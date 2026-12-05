# Physical-scale inverse theorem for multilinear phases on integer B₃ blocks

For d≥2 let B_i⊂[0,M_i] be integer B₃ blocks with |B_i|≥η M_i^(1/3), M_i≥1, and M_* =∏ M_i. The coefficient α can vary with all the blocks. Define the height

    H(α;M_*) = min_(q≥1) max(q,M_*‖qα‖).

Let C_d(α) be the supremum of |E e(α∏ x_i)∏ F_i(x_without_i)| over all complex functions bounded by one on the respective proper faces. All expectations are uniform over the Cartesian product of the blocks. Then, along any family with min_i M_i→∞,

    C_d(α)→0    if and only if    H(α;M_*)→∞.

More explicitly, if C_d(α)≥δ and all M_i are sufficiently large in terms of d,η,δ, there exist 1≤q≤C_(d,η,δ) and p∈Z such that |qα−p|≤C_(d,η,δ)/M_*. Conversely C_d(α)≥c/H(α;M_*) with an absolute constant c>0. Any additional lower multiaffine terms leave this cut norm unchanged, since their phases factor through the proper faces. The precision 1/M_* here goes beyond mere escape from every fixed rational coefficient.

## A local integer inverse lemma

Suppose at least ρ|B| points of one rich B₃ block B⊂[0,M] lie in ‖t b+u‖≤ε, where εM≤K and K is fixed. Then, provided M is sufficiently large in terms of η,ρ,K,

    ∃ q∈[1,C_(η,ρ,K)]: ‖q t‖≤C_(η,ρ,K) ε/M.

Partition [0,M] into a bounded number depending only on K of intervals of width at most M/(8K+8). In one interval are at least c_K ρ|B| selected points. Lift each near-integer t b+u by an integer k_b as in [CrossBlockBilinearWeyl.md](CrossBlockBilinearWeyl.md). The determinants of all difference vectors (b−b₀,k_b−k₀) have absolute value ≤4ε M/(8K+8)<1. Thus all are integer multiples j(q,p) of a primitive integer vector. Choosing a base point among them, each |j|·|q t−p|≤2ε. The index span L of this primitive progression is at most M/q; it is also at most 4ε/|q t−p| when that denominator is positive. The triple count requires 3L+1≥k(k+1)(k+2)/6 for k≥c_K ρη M^(1/3) selected points. Therefore L≥c_(η,ρ,K) M for all sufficiently large M. Both assertions on q and its error follow immediately; zero error causes no difficulty. The same proof applies to a translated block by changing u.

The noninverse version of this estimate at ε=1/N, M≤N, is

    K_arc/|B| ≤ C_η (M^(−1/3)+H(t;MN)^(−1/3)).

Indeed within each of the sixteen old cells the index span is O(min(M/q,1/(N|qt−p|))); the minimum is bounded by M/H(t;MN). A singleton contributes at most one more point per cell.

## Two variables and the inductive extraction

For d=2 combine this sharper arc bound with the sixth-moment estimate of CrossBlockBilinearWeyl,

    C_2(α) ≤ C_η (M^(−1/3)+H(α;MN)^(−1/3))^(1/6),

where M is the smaller length. Thus explicitly q and MN‖qα‖ are O_η(δ^(−18)) if M≫_ηδ^(−18) and C_2(α)≥δ.

For general d, the box inequality of [CrossBlockFourTermWeyl.md](CrossBlockFourTermWeyl.md) and C_d(α)≥δ give a lower bound δ^(2^d) for the complete box moment. Fixing the d primed variables suitably gives an unweighted correlation at least δ^(2^d) for a multiaffine polynomial in the other d variables whose top coefficient is ±α. Relabel so the last two lengths M,N are the largest. For a positive proportion of the remaining choices, their conditional bilinear correlation has magnitude bounded below in terms of δ,d. Applying the d=2 inverse result gives a bounded integer denominator q and ‖q t‖≤C/(MN), where t is the conditional bilinear coefficient. There are only boundedly many possible q, so one works on a positive proportion of the tuples. The function q t of these remaining d−2 variables is multiaffine, with top coefficient ±qα.

We detail the elementary iteration. If a multiaffine F(z₁,…,z_k) is within ε of an integer on a ρ-proportion of its block product, a positive proportion (at least ρ/2) of parameter choices (z₂,…,z_k) have a good last fiber of relative size at least ρ/2. On each such fiber write F=z₁G+U. Apply the local inverse lemma to obtain q₁ bounded and ‖q₁G‖≤C ε/M₁. Fix one q₁ by pigeonhole; the new event still has a positive proportion depending only on the previous constants. Its polynomial has one fewer variable and its leading coefficient has been multiplied by q₁. At the first step ε=C/(MN), so ε M₁ is bounded since M₁≤N. At each further step ε has acquired an additional denominator, and every remaining block is ≤N. Thus the hypotheses continue to hold, and all constants and all denominators stay bounded in terms of d,η,δ. After finitely many steps we obtain ‖q'α‖≤C/M_* with q' bounded. No rate of irrational approximation for a fixed real number is assumed.

## The converse

Choose q,p attaining height H, so q≤H and |α−p/q|≤H/(q M_*). In the first block partition by residue modulo q and by a length interval of width at most M₁q/(20H). The number of cells is O(H), so one has at least c|B₁|/H points. Choose b₀ in that cell, use its indicator as a proper-face weight (d≥2), and use the proper-face phase e(−α b₀∏_(i>1)x_i). For every surviving tuple the rational part of (α(x₁−b₀))∏_(i>1)x_i is integral and the remaining absolute phase argument is ≤1/20. Its real part is bounded below by a positive absolute constant. This proves C_d≥c/H. Together the two bounds give the equivalence, including families on which H oscillates (pass to subsequences for the only-if direction).

## Polynomial spectral consequence for the uniformly counted true signed triples

Let Γ_N be the signed-triple label set from CrossBlockFourTermWeyl on one rich block in [0,N]. If a real cubic P_N(t)=a₃t³+a₂t²+a₁t+a₀ has |E_(t∈Γ_N)e(P_N(t))|≥δ, there is a common integer q=O_(η,δ)(1) such that

    ‖q a₃‖=O_(η,δ)(N^(−3)),    ‖q a₂‖=O_(η,δ)(N^(−2)).

Coefficients may change with N. To see the cubic assertion, write the average as the full ordered average over A_N³ with an O(1/|A_N|) error (pair symmetry and excluded degeneracies). Only the monomial −6a₃abc in P_N(a+b−c) uses all three coordinates. The d=3 inverse result applies directly; its fixed multiplier 6 is absorbed in q. Having written a₃=p/q₃+O_(η,δ)(N^(−3)), split the cubic character as a bounded-period rational cubic character and a smooth e(O_(η,δ)(1)(t/N)³) on [−1,2]. The former has a finite linear Fourier expansion. The latter can be approximated uniformly to accuracy δ/10 by a bounded finite linear Fourier expansion on that compact interval, with term count and coefficient bounds depending only on η,δ (extend smoothly to a slightly larger period; the parameters range in a compact set). Some remaining quadratic correlation with a modified linear coefficient is consequently bounded below. Freeze one of the original three coordinates and apply the d=2 inverse theorem to the other two. This extracts the stated approximation to a₂; take a common multiple of the bounded denominators. There is no corresponding conclusion here for the linear coefficient, since individual vertex blocks can have a Bohr bias.

These are genuine inverse-arithmetic conditions on the original integer labels. They do not claim that a positive lower cubic density B₃ set exists or that the unrestricted root is complete.
