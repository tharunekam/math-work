# Uniform packing at microscopic successor offsets

Let the full ordinary Euler product have bounded upper density at an interior real centre x. For each dyadic P and 0<u≤1 define

    L_P(u) = P/log P · Σ_{P≤p<2P, 0<|p−Q_A|≤u} 1/A,

with all squarefree A, R_A=φ(A)/A>x, Q_A=R_A/(R_A−x), and p>P⁺(A) prime. The bound

    L_P(u) ≪_x u [1+log(1/u)/log P]                                 (1)

is uniform even for superpolynomially small u, without any bound on A. If A≤P^C, with fixed C>1, the right side improves to O_{x,C}(u) on the whole range 0<u≤1.

For a term in the sum, with n=Ap and δ=p−Q_A,

    R_n−x = x δ/[p(Q_A−1)].

Hence |R_n−x|≤c_x u/P² for large P. Use Z=(P²/u)² as a common cutoff for these children. Their patterns are distinct because p is the largest prime factor, and they have masses V(Z)/φ(n). The omitted independent loss has expectation ≤Σ_{j>Z} j⁻²≪1/Z. With probability at least 1/2 it is ≤u/P² for large P. Bounded upper density at the original centre therefore gives

    Σ 1/φ(n) ≪_x (u/P²)log Z.

Since p≤2P and φ(n)≤Ap, Σ 1/A≤2P Σ 1/φ(n), proving (1). For the capped statement, the single-cylinder separation |R_n−x|≥c_x/[n log(2n)] for squarefree n gives |δ|≫_{x,C}P^(1−C)/log P. For completeness, the cutoff n² forces the pattern n with probability ≫1/[n log(2n)]; the remaining mean loss is O(n⁻²), and the upper density in the resulting centred interval forces the asserted separation for large n. If a capped term exists, log(1/u)≪_{x,C}log P and (1) applies. All estimates include both signs and all parents.

A uniform integrability consequence for bounded log-height parents is, for 0<s<1,

    P/log P · Σ_{0<|δ|≤u, A≤P^C} 1/(A|δ|^s) ≪_{x,C,s} u^(1−s).

This follows by integration by parts against L_P(v)≤C'v, or by summing dyads. At the borderline s=1 and every α>1, the variant with denominator A|δ|[log(e/|δ|)]^α is O_{x,C,α}([log(e/u)]^(1−α)), uniformly after the same normalization. For unrestricted A, (1) instead gives O_{x,s}(u^(1−s)[1+log(1/u)/log P]) in the subcritical assertion. The actual signed-excess numerator has the borderline unsoftened 1/δ, which the packing estimate does not integrate to a uniform constant.

There is also a direct all-parent dispersion statement for the unsoftened positive U_n on each individual microscopic dyad. Let D=D_P be arbitrary in (0,1], restrict D≤δ≤2D and A≤P^C, and put H=P²/D. If the ordinary derivative is finite, for any interval J in a fixed compact set the normalized weighted measure satisfies

    (log P) Σ_{H(R_n−x)∈J} U_n ≪_{x,C} |J|+o(1),                      (2)

uniformly in J and D as P→∞. Here the sum has the displayed P, D and height restrictions; the o(1) can be chosen independently of D. Indeed an occupied dyad has log H comparable to log P by the preceding separation. On that dyad T_n is comparable to H, by the exact identity above. Thus U_n≪_{x,C} H/[n log² P]. Use the same disjoint children at cutoff H² and independent tail loss at most H⁻³ᐟ² with probability 1−O(H⁻¹ᐟ²). The finite ordinary derivative bounds the enlarged full probability by (d|J|+o(1))/H, uniformly in J on the compact and all H≥P². Since V(H²) is comparable to 1/log P on occupied dyads, (2) follows. The bounded compact can in fact be fixed depending solely on x, since H(R_n−x)=x(δ/D)/[(p/P)((Q_A−1)/P)] is bounded above and below there. The same proof works on each negative wing using the positive analogue of U_n with |R_n−x|. Thus an active offset dyad of any depth cannot concentrate its full signed-excess contribution at a single normalized terminal ordinate. Equivalently it cannot concentrate along any finite number of shrinking bands about δ/D=c_P(p/P)^2 with bounded c_P; the difference between the ordinate and x(δ/D)/(p/P)^2 is O_x(1/P) since |δ|≤2. A continuum of parent multiplicities and origins is retained.
