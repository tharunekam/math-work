# One nearly order-three integer set with a sharp hierarchy of exact higher-order subrows

For every η>0 there is an infinite ordinary Sidon set A with counting function comparable to N^{1/3}, and with the global (1−η) triple-uniqueness conclusions of DiscreteNearUniqueCubicSidon.md, for which the following hold simultaneously.

- For **every fixed h≥2**, the largest cardinality of an ordinary B_h subset of A∩[1,N] is N^{1/(2h−1)+o(1)}.
- There are nested infinite sets A=S₂⊇S₃⊇S₄⊇⋯. Each S_h is ordinary B_h, including repetitions, and has c_h N^{1/(2h−1)}≤|S_h∩[1,N]|≤C_h N^{1/(2h−1)} at every sufficiently large N. Thus one infinite coherent choice for each h gives the correct finite exponent at every horizon.
- These sets may also inherit the prescribed output exclusions of CubicSidonPrescribedOutputAvoidance.md. The ambient A in this simultaneous sharp hierarchy has singular shell dimension 7/8. For the **separate** exact-dimension-2/3 ambient example, the lower subrow construction applies just as well; the finite upper counting exponent there need not match by this argument.

In particular a cubic-sized genuine Sidon parent can have almost every triple globally unique, yet its best genuinely B₃ subsets have exponent 1/5, even when a different optimal subset is chosen at every cutoff. This does not bound genuinely B₃ sets outside this constructed parent.

## Adjusting the singular shell dimension

In StationarySingularCubicMeasure.md take Q=8^8 and retain one random residue class of child labels modulo 8 at each parent. There are Q/8=Q^{7/8} equally weighted children. The difference bands [7,Q−7] and the shell support [3,4] are unchanged in form. Shmerkin's tree theorem gives a real Fourier decay exponent p with 1/3<p<7/16, after the same smooth restriction and normalization. The shell probability has mass at most C r^{7/8} on every interval of length r. This follows by bounding the number of level-n cells met by an interval with Q^{-n-1}<r≤Q^{-n}. Thus the integer cell weights w_x satisfy

    Σ_{1≤x≤N} w_x ≍ N^{1/3},       sup_{R shell} w_x ≤ C R^{1/3−7/8}=C R^{−13/24}.

The near-Sidon and prescribed-output proofs still apply. Their required weighted two-slot bounds now even have geometrically decaying shell majorants, since the peak times the shell mass is O(R^{2/3−7/8}). The global three-unit-sign bounds follow from the same separated shell argument. Sampling independently with probabilities θw_x and deleting the prescribed-largest offending sites as in the earlier paper yields the ambient A. A is contained in the underlying independent raw sample.

One additional bound is needed to thin to genuine higher-order rows. For **any three fixed nonzero integer coefficients**, any three specified shells, and any integer target t, the weighted number of solutions with one free site in each specified shell is bounded by a constant depending on the coefficient list but independent of t and the shells. No assertion about *summing* this estimate over all shells before thinning is needed. Indeed a physical shell restricted convolution on the real line has uniformly bounded density by the Fourier estimate of StationarySingularCubicMeasure.md. Composing a factor with a nonzero coefficient substitutes that coefficient times the frequency in its Fourier bound; the same three-factor integral still bounds the density. After rounding the three real sites down to integers, the output error is at most the sum of absolute coefficients. Summing the disjoint cell products gives the stated bound. The analogous per-shell estimate holds in the endpoint model using its logarithmic Fourier envelope. For at most two free variables the previous global nonzero-coefficient bounds already suffice.

## A uniform weighted equation estimate

Fix h≥3, put α=1/(2h−1) and b=1/3−α>0. For sites n≥1 set v_n=w_n n^{−b}. Then Σ_{n≤N}v_n≍N^α, by geometric shells. Consider a nontrivial linear equation in r distinct site variables with fixed nonzero integer coefficients and arbitrary target. For estimates we can drop the distinctness restriction. Uniformly through N its total v-weight is

    O(1) if r<2h−1,
    O(1+log N) if r=2h−1,
    O(N^α) if r=2h.

For r≤2 use the one- and two-slot bounds. Otherwise arrange the r shell exponents j₁≥⋯≥j_r≥0, where the corresponding scales are Q^{j_i}, and sum over the finitely many assignments of variables to this order. Pay freely for variables 4 through r, of mass O(Q^{αj_i}), and apply the specified-shell three-slot bound to the first three, retaining their taper factors Q^{−b j_i}. Define differences d_i=j_i−j_{i+1} with j_{r+1}=0. In the product bound the coefficients of d_i in the exponent of Q are −b at i=1, −2b at i=2, and iα−1 for i≥3. Their sum constraint is Σd_i≤log_Q N+O(1). For r<2h−1 every coefficient is negative and the unrestricted geometric sum converges. At r=2h−1 precisely the last coefficient vanishes, which costs a logarithm. At r=2h the last equals α. Sum out that last difference first. This gives O(N^α) times geometric sums in the other differences with their coefficients decreased by α, all strictly negative. The bounds do not depend on the integer target produced by already fixed variables.

## Choosing a nested infinite family

Start with the near-Sidon A=S₂ and its independent raw upper sample. Write α₂=1/3. Inductively suppose S_{h−1}(N) is comparable to N^{α_{h−1}}, and it is contained in a raw product sample with independent site probabilities θ_{h−1} w_n n^{−(1/3−α_{h−1})}. Independently retain each site with probability d_h n^{−(α_{h−1}−α_h)}, for a fixed small d_h>0. The thinned S_{h−1} has count bounded below by c d_h N^{α_h} at all sufficiently large N almost surely. Conditional on S_{h−1}, its mean has this lower bound since on [1,N] the retention factor is at least d_h N^{−(α_{h−1}−α_h)}. Its upper bound O(d_h N^{α_h}) follows by summing dyadic shells and using the upper count for S_{h−1}. Its conditional variance is at most its mean, so dyadic Chebyshev and Borel–Cantelli, then monotonicity, prove the assertion. The inductive lower and upper coefficients can be chosen deterministic; the almost-sure onset can depend on previous choices.

The product of all the unpurged retention indicators up to this stage is, marginally, an independent sample with probabilities θ_h v_n, θ_h=θ_{h−1}d_h. It dominates the thinned S_{h−1}. Look in this product sample for every primitive nontrivial collision of two ordinary h-sums. Cancel common sites with multiplicity and collect the remaining distinct variables. The result is one of finitely many integer equations on r≤2h distinct sites with nonzero coefficients of modulus at most h. A raw occurrence is indexed by these actual distinct sites, with at most a fixed number of role choices. The preceding lemma bounds its total expected count through N by

    C_h θ_h^{2h} N^{α_h} + O_h(1+log N)

for θ_h≤1. Given at least one prescribed site in a pattern, at most 2h−1 unknowns remain. Its weighted completion cost is O_h(1+log N) uniformly in all the fixed locations. The exact-intersection variance estimate of DiscreteNearUniqueCubicSidon.md gives variance O_h((1+log N) times the mean). Dyadic Chebyshev and Borel–Cantelli give an upper bound C'_h θ_h^{2h}N^{α_h}+o(N^{α_h}) for every large N.

Delete the largest site of every such primitive raw collision from the thinned S_{h−1} if present. A site ≤N deleted in this way is certified by a collision with all sites ≤N. Any nontrivial h-sum collision in the retained family would give one of the eliminated primitive occurrences. Choosing d_h fixed and sufficiently small makes the number lost less than half the thinned lower bound, since θ_h^{2h} is of higher order in d_h than d_h. This constructs S_h with the claimed all-horizon lower and upper count. Each step has probability one conditional on prior rows for the count estimate; the joint product-sample collision estimates hold almost surely for the specified constants. Intersect these countably many probability-one events to obtain the full nested chain.

## The upper bound within the same ambient row

Use the enumeration theorem of Dellamonica, Kohayakawa, Lee, Rödl and Samotij, *The number of B_h-sets of a given cardinality*, Proc. London Math. Soc. 116 (2018), 629–669, DOI 10.1112/plms.12082. Its counting bound implies that for every fixed small ε>0 and h, the number of ordinary B_h t-subsets in [1,X] is at most (X/t^{h−ε})^t once t≥X^{1/(2h−1)+ε} and X is sufficiently large. A fixed constant in this estimate does not affect the use below.

On [X/2,X] the raw site probabilities are at most C X^{−13/24}. For t=ceil(X^{1/(2h−1)+ε}), the expected number of t-site B_h subsets of the raw sample in this half interval is at most

    (C X^{11/24}/t^{h−ε'})^t

with a fixed ε'≤ε sufficiently small. The power is strictly less than one by a power of X: h/(2h−1)>1/2>11/24. Apply the counting bound with ε' (and take X large). These probabilities are summable on dyadic X. Almost surely every such shell therefore has maximum B_h size O_{h,ε}(X^{1/(2h−1)+ε}). Summing over the dyadic shells of a prefix preserves the exponent. A countable intersection over positive ε→0 and h≥3 gives the asserted N^{1/(2h−1)+o(1)} upper bound for the retained A. For h=2, A itself supplies both bounds. The infinite subrows above give the matching lower exponents simultaneously.

References: https://doi.org/10.1112/plms.12082 and https://arxiv.org/abs/1510.07596. All bounds here concern this explicitly specified class of random ambient rows, with a deterministic realization by the probabilistic method.
