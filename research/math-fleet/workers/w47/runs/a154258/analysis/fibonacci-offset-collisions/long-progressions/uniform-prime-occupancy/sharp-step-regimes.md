# The three sharp arbitrary-spacing regimes

Write A(a,d,L)={a+hd:0≤h<L}, λ=log_φ L. The maximum number of these inputs any one odd prime can genuinely represent is the maximum number of eligible original shifts in one translated A. The following are sharp uniform asymptotics, with absolute O(λ+1) errors and no restrictions on how the allowed step grows with L.

|Allowed steps|Sharp coefficient of λ²|Steps attaining it|
|---|---:|---|
|All d≥1|4/9|1|
|All d≥2|2/9|2, in each initial parity|
|All d≥3|1/6|3 and 4|
|All odd d≥3|1/6|3|
|All even d with an odd divisor >1|1/12|6, in each initial parity|

In particular for all sufficiently large L the overall maximum over d occurs only at d=1. After excluding d=1 it occurs only at d=2. The third row gives a sharp coefficient without asserting uniqueness of d=3 or 4.

## A uniform modular bound for ordinary Fibonacci labels

For every odd prime q, every start and residue r, at most six of sixteen consecutive Fibonacci values are equal to r modulo q. The same is true for sixteen consecutive terms in any progression of indices of step three. It is essential here that the constants and block lengths are independent of q.

Let G_0,G_1 be the starting pair of either sequence. Its recurrence is G_(i+2)=cG_(i+1)+G_i, with c=1 or 4 respectively; for the latter use F_(s+6)=4F_(s+3)+F_s. The pair is nonzero modulo q: ordinary consecutive Fibonacci values are coprime, while F_(s+3)=F_s+2F_(s+1), and q is odd. Express each G_i as w_i·(G_0,G_1) using integer rows w_0=(1,0), w_1=(0,1). If seven terms coincide modulo q then the six row differences from the first term annihilate the same nonzero vector. All their 2×2 determinants must vanish modulo q. Compute the gcd of these determinants for each of the 11,440 choices of seven indices from sixteen. For c=1 the gcd histogram is {1:10660,2:711,4:69}. For c=4 it is {4:11392,8:32,64:16}. Every gcd is a nonzero power of two. This proves the bound for all odd primes simultaneously. modular-certificate.cjs uses exact integers and enumerates the subsets explicitly; the accompanying JSON includes all aggregate counts.

## Consequences for a complete progression

Use the near/far decomposition proved in theorem.md. Only pairs with both coordinates in [d,2Ld) contribute quadratically; the large-coordinate intervals have lengths M≤λ+O(1), N≤λ/2+O(1). If q is any odd prime divisor of d, fix a squared index t. Then F_s is constrained to one residue mod q. In each of the three possible residues for s mod 3, the sixteen-term bound shows there are at most (3/8)(M/3)+O(1) possible ordinary s. The number of t in each residue mod 3 is N/3+O(1). Summing over the eight admissible pairs gives (1/3)MN+O(M+N+1), or at most (1/6)λ²+O(λ+1). If d is also even, only four residue pairs have the required parity, giving (1/12)λ²+O(λ+1).

The only remaining d≥3 have 4|d. Reduction modulo four and the six-index period yields original eligible pair counts (4,10,12,6) out of 36 pairs by sum residue. Their maximum 12/36 again gives coefficient 1/6. This covers all steps in the third row. For the first two rows combine these strictly smaller uniform bounds with the parity and prefix formulas in theorem.md.

For attainment at any fixed d, choose bounded a in the desired residue and count genuine sums with F_s≤dL/4 and F_t²≤dL/4. Except for O(log L) boundary or duplicate values, the leading count is the number of admissible residue pairs in a complete joint period divided by twice its square, times λ². The duplicate bound follows from the archived exact unrestricted collision classification. For d=3, residue two has 192 admissible pairs in a joint period 24, giving 192/(2·24²)=1/6. For d=4 residue two gives 12/(2·6²)=1/6. For d=6 the two residue classes 2,5 each give 96/(2·24²)=1/12 and have opposite parities. For d=2 both parities have 4/(2·3²)=2/9. The common prime itself is genuine: fix p=3 and translate the input progression by p. The statements concern where this fixed prime is an actual summand of the original formula.

Whenever all L inputs in any of these progressions are represented, the union of genuine prime choices therefore contains at least (6+o(1))L/λ² for d≥3, or (12+o(1))L/λ² for even d having an odd divisor. The matching and palette arguments from theorem.md apply unchanged with these constants.
