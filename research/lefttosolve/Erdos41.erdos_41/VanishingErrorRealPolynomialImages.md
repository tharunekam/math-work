# Vanishing physical errors around moving real polynomial images

Fix h∈{2,3,4}, a₀>0, and let 0≤η≤1/2. For an ordinary B_h set of integers, a physical interval I of diameter R, and any moving real polynomial P of degree h with leading |a|≥a₀, count its distinct row vertices y in I satisfying |y−P(x)|≤η for some integer x. There are constants c_h>0 and C_{h,a₀} such that, uniformly in every coefficient and physical translation,

    m ≤ C R^(1/h)(η+E_h(R)),

where E₂(R)=exp[−c₂ log R/log log R] and E₃(R), E₄(R)=(log log R)^(−c_h), for large R. In particular even an arbitrarily slowly vanishing physical tolerance rules out a positive critical proportion of the sites. For η=0 the exponents and constants in `MovingRealPolynomialImages.md` are sharper. The result concerns real values within an error in physical integer units, with no prescribed relation between x and the rank of y.

## From many near-integers to an integer-valued model

Write ρ=m/R^(1/h). Packing all h-fold multisets into the physical interval gives ρ=O_h(1). Select one witness x per physical vertex. For η<1/2 these witnesses are automatically distinct. If η=1/2, each input is assigned to at most two outputs, which costs at most a factor two. Factoring P−midpoint(I) over ℂ localizes every witness within distance ((R/2+η)/|a|)^(1/h) of a root. A single input interval thus contains at least m/(2h) distinct selected witnesses. Enlarge and translate this interval to a consecutive integer domain [N] of length N asymptotic up to fixed multiplicative constants to R^(1/h), with the constants depending only on h,a₀. The translated polynomial keeps the same leading coefficient. The selected distinct witnesses occupy proportion κ≥c_{h,a₀}ρ in [N].

If η≥κ/16 we already have the asserted η term. Otherwise test P(n) modulo one against the triangular function F(t)=max(0,1−4||t||/κ). Its circle integral is κ/4. Each near-integer input contributes at least 3/4, so its empirical mean is ≥3κ/4. The Lipschitz norm is ≤1+4/κ. Thus the polynomial orbit on the circle fails δ-equidistribution with δ=cκ² for an absolute c>0.

Apply Green–Tao's quantitative Leibman theorem on the circle to the degree-h filtered polynomial sequence P(n) mod 1. There is an integer k with 1≤k≤C_h κ^(−C_h) and, writing P(n)=Σ_{j=0}^h αⱼ binom(n,j), each coefficient obeys ||kαⱼ||≤C_h κ^(−C_h)/N^j for j≥1. Use the absolute value of the character if necessary. Choose nearest integers bⱼ to kαⱼ, including b₀, and write g(n)=Σ bⱼ binom(n,j). This is integer-valued on all integer inputs; uniformly for n∈[N] we have |kP(n)−g(n)|≤C_h κ^(−C_h).

For each of the selected m/(2h) distinct vertices, the integer ℓ=k y−g(n) has magnitude ≤kη+C_h κ^(−C_h)≤C'_h κ^(−C'_h). Pigeonholing ℓ retains ≥c_h m κ^C sites. Each is an exact integer value of the *same* real polynomial Q=(g+ℓ)/k. Its leading coefficient differs from that of P by at most C_h κ^(−C_h)/(k h! N^h). Provided κ^(−C_h)=o(R), this gives |leading(Q)|≥a₀/2. This proviso already holds whenever ρ is larger than the claimed E_h(R), since both proposed rates are R^(−o(1)). The fixed physical row and its interval stay exactly the same.

Apply the exact moving-polynomial result to Q and these retained sites. For h=3,4 this gives ρ^(C+1)≪(log log R)^(−1/24+o(1)) or ≪(log log R)^(−1/72+o(1)), respectively. For h=2 it gives ρ^(C+1)≪exp[−((log 2)/4−o(1))log R/log log R]. Decreasing c_h proves the three claims. The power C in the inverse equidistribution theorem depends on h; the lower bound a₀ enters the multiplicative constants. No Diophantine assumption on the moving coefficients is made.

The equidistribution input is Green and Tao, *The quantitative behaviour of polynomial orbits on nilmanifolds*, Annals of Mathematics 175 (2012), 465–540, Theorem 2.9 and its C-infinity norm in binomial coordinates, arXiv:0709.3562v6. The exact B_h subimage input and its computation are on branch at `4fda813fab5326f9347d2547ffcb4175e05a96ff`. The cubic Vandermonde arithmetic is separately kernel-checked at `178ab894e9b495885938fba4f9a230d65b79b41e`. The quantitative Weyl application and this analytic error transfer are paper proofs.
