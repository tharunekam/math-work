# Uniform lower density among distinct Fibonacci shifts

Write D_e(R,λ) for the distinct admissible shifts x=F_s+F_t² in R^λ<x≤R with (1+x) mod 2=e, where 0≤λ<1 is fixed. For each integer n with n mod 2=e and n≥R+3, and every set P of at most 35 odd primes, write U for those x in D_e(R,λ) for which no p∈P divides n−x. The choices of n and P may depend on R. Then

$$
\liminf_{R\to\infty}\;\inf_{n,P}\frac{|U|}{|D_e(R,\lambda)|}
\ \ge\ \frac{1}{16\,9^{35}}.
$$

The result holds even when each p has an arbitrary forbidden residue a_p in place of n mod p. In particular, the proportion missed by the 35 most frequent least prime factors has a uniform positive lower bound. One may choose all 35 odd primes through 151. This forces a positive proportion of the distinct candidates to have no prime factor below 157 for both input parities.

## Counting

Put L=log_φ R and B=6·3^35. Binet's bounds imply that the set of index pairs s,t≥2 with F_s+F_t²≤R differs by O(L) lattice points from the rectangle [2,L]×[2,L/2], with integer endpoints rounded. Indeed a constant expansion and a constant contraction in each coordinate bracket the set; for the lower bracket, use max(F_s,F_t²)≤R/2. After subtracting the corresponding rectangle at R^λ, the number of index pairs before applying parity is (1−λ²)L²/2+O(L). The finitely many initial indices and the case λ=0 contribute O(1) at the inner edge.

Tile this rectangular difference with complete disjoint B-by-B boxes. The boundary strips have O(BL+B²) lattice points, uniformly in n and P. By the translated-rectangle theorem at `0b43ed07093f177549290b7379622b8c8ac66480`, every box contributes an eligible escaping pair. This gives at least (1−λ²)L²/(2B²)−O_B(L+1) escaping pairs. The two parity patterns for e=0 are (even,odd) and (odd,even). For e=1 both Fibonacci entries must be odd. The Fibonacci parity cycle therefore has density 4/9 in the full grid for either e. Hence there are 2(1−λ²)L²/9+O(L) eligible pairs in the annulus.

The exact shift-collision theorem at `681511bdf83e0f4f845acdee080c40326decf285` bounds by O(L) the total surplus of ordered admissible pairs over distinct shift values below R. Restriction to any subfamily can only decrease this surplus. Thus both counts have the same respective leading bounds for *distinct shifts*, even for the R-dependent choice of prime residues. Dividing gives 9/(4B²)=1/(16·9^35). This argument requires only the older collision bound; the exact correction of L/3+O(1) is available in the same source.

There is also a version independent of the collision classification. For λ=1/2 take L/8≤s≤L/4 and L/3≤t≤5L/12. For sufficiently large R these shifts lie between √R and R. Since all t exceed the largest s and F_{t+1}²−F_t²>F_t for t≥3, all shifts in this rectangle are distinct. Tiling gives ≥(1+o(1))L²/(96B²) distinct escapes for every n,P. Similar separated subrectangles work for each fixed 0≤λ<1.

This density statement is pointwise in n and concerns prime divisibility. It does not count how many of the residuals are themselves prime.
