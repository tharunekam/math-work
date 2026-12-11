# Active one-sided primes strengthen the actual pinned palette obstruction

This continuation strengthens the generation 125 quotient-residue argument. A one-sided nonunit at a split prime is not merely a fixed orientation bit: whenever the common residue is nonzero, it also permits cancellation. This gives a linear obstruction to the new chord coupling, despite genuine cross-axis norm coincidences.

Use the same common-height equal-norm model A_h(x)=U_h(x+i), N(U_h)=Q, with full squarefree split-prime orientation cube and arbitrary distinct integer scalars x≡−t_h(p) mod p, where t_h(p) is the selected split root. Fix ONE nonzero opposite point B=Qz. Its actual normalized distance d_h(x)=N(x+i−conj(U_h)z) has residue
    d_h ≡ 2 t_h conj(U_h)(t_h) z(t_h) mod p.
It is independent of x and is zero exactly when z(t_h)=0. Partition primes into U (both quotient components nonzero), O (exactly one nonzero), Z (both zero). Write H,P,C for the products respectively. In a common residue fiber, all O bits are fixed. Let P_+ be the product of those O primes at which the selected component z(t_h) is nonzero; P_+ is common to the fiber.

For distinct h,g in one fiber, write U_h=D0 D, U_g=D0 conj(D), with D containing just the differing-bit factors. Let E=N(D)=E_U E_Z (no O differences), M_U=H/E_U. At any matching U prime or active O prime, the displayed residue formula permits cancellation of 2t_h z(t_h), so the conjugate axes agree in their nonzero split component, and agree at zero in the other component. Thus U_h−U_g is divisible by that rational prime. Since U_h−U_g=2i D0 Im(D) and D0 has a nonzero split component at each matching prime, each such p divides 2 Im(D) in Z. Unique Gaussian factorization gives Im(D)≠0 for differing words. Consequently
    (P_+ M_U)² ≤ 4 E_U E_Z.                         (1)
This is a necessary inequality for equal residues of ACTUAL normalized norms. It adds active O primes to the cancellation product in the previous generation's bound.

## Strong singleton half of the cube

Since M_U≥1 and E_U E_Z≤HC, any axis with P_+²>4HC has a singleton residue fiber. If P>4HC, complement the O bits while holding the U and Z bits fixed. The active products of a paired pattern multiply to P; at least one exceeds sqrt(4HC). Hence at least half the full axes are singleton residue classes. For equal quota L, each contributes at least ceil(L/2) actual pinned labels, by the quadratic line-circle bound. Distinct residues yield disjoint actual labels. With n equal to the A cardinality,
    K ≥ (number of axes)/2 * ceil(L/2) ≥ n/4.      (2)
For arbitrary masks and unequal quotas use the sum of ceil(L_h/2) on good singleton axes; the half-mass conclusion uses the full cube with equal quotas.

In the chord construction, c=R or S, H=5, C=c, P=M/c. The multiplier k0+5a is a unit at every prime of M and at 5, so every p outside c except 5 is one-sided, not both-unit. Because T≥400 L² b² S/R, P/c≥TR/S≥400 L²b²>20. Therefore (2) applies at every B of the new family. This is a rigorous linear obstruction, not inferred from the six quadratic experimental counts. Even though it improves previous variable-block controls by actual designated collisions, the family cannot solve the balanced little-o problem.

## Refined weighted Plotkin bound

Let W=log H, V=log C, J=log P, A=log P_+. Equation (1) gives
    3 log E_U + log E_Z ≥ 2W+2A−log 4.
For a fiber of t≥2 axes, each varying bit separates at most t²/4 unordered pairs. Summing gives
    (t(t−1)/2)(2W+2A−log 4) ≤ (t²/4)(3W+V).
If D_A=W+4A−V−2log 4>0, this implies
    t ≤ 1+(3W+V)/D_A.
The same upper bound also holds for t=1. At least half of the full axes have A≥J/2 by complementing O bits. When D=W+2J−V−2log 4>0, their residue fibers all have size at most 1+(3W+V)/D. Every fiber has one active product, so it consists entirely of such axes or entirely of others. Summing their actual line-circle palette lower bounds and dividing by this maximum gives
    K ≥ n/[4(1+(3W+V)/D)].
If W+5J>3V+5log 4, the five-word version of the same sum bounds each such fiber by four and yields K≥n/16. Indeed ten pairs give 10(2W+2A−log4)≤6(3W+V), i.e. W+10A≤3V+5log4. Strict inequalities are important.

In particular any full equal-quota family at the root scale with rational divisor weights near the boundary W+J≈V must suppress the weighted one-sided mass J as well as ensure large Z. More precisely if D>0 then root compression forces D/(3W+V)=o(1/sqrt(log n)) whenever the denominator is positive, by the displayed actual lower bound; if D≤0 this particular estimate is vacuous. This is a necessary restriction, not a positive construction. It strengthens the previous condition that each quotient merely have many rational divisors. It does not assume dyadic prime sizes or a full physical CRT period.

## Exact audit and review

active-one-sided.js reconstructs the six chord configurations from the pinned seed list, checks actual normalized residues at every axis and B, independently classifies both split components, verifies the singleton inequality and half-axis count, and checks (1) for all equal-residue distinct-axis pairs. It also computes the complete pinned distance sets by exact integer arithmetic. See active-one-sided.json for counts. The ordinary proof was reviewed by the same worker, not an external independent reviewer. Cancellation requires nonzero z(t_h); it is not performed at inactive O or Z primes. The pair products are rational distinct prime products; no inference of norm equality from congruence. Full-cube and equal-quota hypotheses are retained. No root proof or publication.
