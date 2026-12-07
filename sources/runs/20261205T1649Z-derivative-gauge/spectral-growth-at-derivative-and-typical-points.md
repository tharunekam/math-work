# Pointwise and typical growth of the Euler moment kernels

Use G_n and K_n from euler-moment-kernels-and-regularity.md. If F′(x)=d exists and 0<d<∞, then, without any rate of differentiability,

liminf K_n(x,x)/n ≥ 1/[π d sqrt(x(1−x))],
K_n(x,x) = O_(x,d,ε)(n (log n)^ε) for every ε>0.

In comparison, for Lebesgue-almost every x∈(0,1), along the fixed sequence n_j=ceil(exp(2^j)), for every ε>0 eventually

K_(n_j)(x,x) ≥ n_j (log n_j)^(1−ε).

These are growth tests on explicit Euler-product moment matrices. They characterize a restriction on possible positive-derivative points and leave their existence open.

## Fixed derivative order at an arbitrary positive-derivative point

The normalized arcsine-kernel trial in logarithmic-rate-spectral-scale.md uses only an ordinary finite derivative for its upper bound on nλ_n, yielding the displayed liminf. Put K=K_n(x,x) and P_n(t)=K_n(t,x)/K. On every fixed compact interval I with x in its interior, Cauchy–Schwarz for the kernel and the compact evaluation estimate give

sup_I |P_n| ≤ C_I sqrt(n/K) (log(2n))³.

For every fixed positive integer j, |P_n^(j)(x)|≤C_(j,I)n^j sup_I |P_n|. For instance map I to the unit cosine parametrization and successively apply Bernstein's trigonometric polynomial inequality; near x the inverse derivative of this coordinate is bounded, and the lower-order chain-rule terms have the same bound. On the other hand, for each even j≥2 the discrete locally uniform sine-kernel limit forces

|P_n^(j)(x)|/(dK)^j → π^j/(j+1).

This follows by differentiating at zero with the second argument fixed at x. Consequently (K/n)^(j+1/2)≪_(x,d,j)(log n)^3. Choose a fixed even j so large that 3/(j+1/2)<ε. In particular a sequence with limsup log(K_n/n)/log log n>0 suffices to rule out a positive finite derivative.

## Lebesgue-typical logarithmic lower bound

Work on a fixed compact interior interval. Apart from a Lebesgue-null set, its points lie in the union of closed sets D on which |x−φ(m)/m|≥1/[C m(log(2m))^k] for every squarefree m, with fixed k>2 and varying C. Indeed the radii for infinitely many exceptional m have finite sum, and one excludes the countably many attained ratios. The fleet neighborhood estimate in one-sided-critical-hausdorff-gauge.md gives μ({t:dist(t,D)≤h})≪_D 1/log(1/h) for small h.

Uniformly for x in the compact interval, the squared normalized arcsine CD trial at t is bounded by C min(1,1/(n²|t−x|²)). Consequently the integral of λ_n(x)=1/K_n(x,x) over x∈D is O_D(1/(n log n)). Indeed for dist(t,D)≤n^(−1/2), the integral in x is O(1/n), and the μ-mass of these t is O_D(1/log n). For the complement, the integral in x is O(n^(−3/2)). Interchange the integrals and use the trial upper bound on λ_n.

The Lebesgue measure of x∈D with K_n(x,x)<n(log n)^(1−ε) is therefore O_D((log n)^(−ε)). This is summable on n_j for every ε>0. Borel–Cantelli, a countable sequence of ε↓0, the countable union of D and compact exhaustion give the almost-everywhere statement.
