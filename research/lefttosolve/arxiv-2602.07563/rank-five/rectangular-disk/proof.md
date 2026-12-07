# Rank-five rectangular matching integrals

Let $C_5(A)$ be the minimum cost of a matching of size five in a rectangular board of independent rate-one exponential costs. For every integer $m,n\ge5$, the physical conclusion is

$$
  \mathbb E\exp\bigl(z C_5(A)\bigr)\ne0
  \qquad\bigl(|z|<mn/5\bigr).
$$

The corresponding polynomial statement extends to all real $m,n\ge5$. Its cleared numerator is nonzero on the larger closed disk $|z|\le26mn/125$. The physical theorem uses the open disk on which the physical recurrence has been proved.

Write $F(m,n,z)$ for the last numerator in the twenty triangular equations, $H(n)=(n-4)(n-3)(n-2)(n-1)n$, and $D(m,n,z)$ for the product of the fifteen off-diagonal pivots. If $L$ is any solution array of the literal division-free recurrence with $L_{00}=1$, row-major induction gives

$$
 H(n)D(m,n,z)L_{55}=F(m,n,z).
$$

Each induction step multiplies the equation by the product of all preceding pivots. The interval of pivots between a predecessor and the current cell is precisely the extra factor in that predecessor's contribution to the new numerator. This identity holds even at a vanishing pivot.

For board offsets $M=m-5,N=n-5$, the coefficient tensor $V$ used in the five-patch disk certificate obeys

$$
  5^{10}F(m,n,mnt)=H(n)(mn)^5 V(M,N,5t).
$$

Both sides are polynomials in $M,N,t$. The difference has respective degrees at most $15,20,15$, established cell by cell. The values on a $16\times21\times16$ grid of distinct integers coincide. Three applications of the univariate root bound establish the identity for every complex triple. A single ring-generic definition of each scalar is shared by the grid, degree proofs, and original array elimination.

The five rectangular parameter patches and their transposes cover the quadrant. Each has an integer polynomial multiplier that makes the constant coefficient strictly dominate the sum of the remaining coefficient magnitudes in each of its 121 coordinate rows. Nonnegative interpolation weights transfer these 605 strict inequalities to the required complex disk, including its boundary. Thus $V(M,N,u)\ne0$ for $|u|\le26/25$. Substitution $u=5z/(mn)$ gives the stated bound on $F$.

On the physical disk, the ghost-integral theorem supplies a solution array with $L_{55}=\mathbb E\exp(zC_5(A))$. The cleared identity now excludes a zero of the integral. The executable endpoints are WastlundRankFiveDirectDisk.spectral_closed, WastlundRankFiveR1.r1_H2, and WastlundRankFivePhysical.literal_integral. The numerical bounds, the original array equation, and the physical conclusion each have their own exact Lean statement.
