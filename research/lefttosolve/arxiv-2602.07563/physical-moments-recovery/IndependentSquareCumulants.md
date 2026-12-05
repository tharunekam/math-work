# Independent exact review of the square-board cumulant certificates

I checked the claimed two-sided inequalities for all orders on the perfect $k$ by $k$ matching board using a second implementation. At ranks $2$ through $12$, the proposed rational radii and finite-order cutoffs pass the tests recorded in [the raw output](evidence/square-hurwitz-through12.txt). The independent extension through $k=16$ verifies exactly 1,475, 1,771, 2,097, and 2,454 finite orders at sides 13, 14, 15, and 16 respectively, followed in each case by the all-order analytic estimate. [Independent rank 13–16 output](evidence/square-hurwitz-13-16.txt)

The computations use the same published physical law and independently reconstruct its rational numerator, certify its roots, and evaluate its logarithmic derivative.

## Reconstructing the physical law

Write $G(u)=\mathbb E\exp(ku C_{k,k,k})=P(u)/Q(u)$, with $P(0)=Q(0)=1$. Proposition 9 bounds the exact numerator degree by $d=k(k-1)/2$. I evaluated the physical recursion (41) at $d+1$ distinct nonpositive rational arguments and multiplied each scalar by the original-coordinate denominator
$$
 Q(u)=\prod_{i+j<k}\left(1-\frac{k(k-i-j)}{(k-i)(k-j)}u\right).
$$
Ordinary polynomial interpolation uniquely determines $P$. Two further rational evaluations at each rank independently test the result. In the triangular recurrence, when the column equals the current row there is no contribution from the same column of the preceding row. Its damping factor is 1. Omitting these terms before division avoids the removable $0/0$ at the final diagonal cell. This verifies the forward Taylor program's indexing and the match to the actual square law.

## A second zero-count method

For each proposed radius $R$, I formed the integer-scaled Cayley transform
$$
 T(w)=(1+w)^dP\left(R\frac{1-w}{1+w}\right).
$$
The disk $|u|\le R$ corresponds to $\Re w\ge0$ and the single omitted point $u=-R$. I checked $P(-R)>0$. Every pivot in the Routh array for $T$, in descending degree order, is strictly positive. The Routh–Hurwitz criterion gives zero roots in the closed right half-plane with no imaginary-axis or zero-pivot exceptional case. The algorithm computes each row by cross-multiplying the first entries of the preceding two rows and divides by their positive integer gcd. It preserves the sign of each pivot and avoids root approximation.

The first implementation's Schur reduction also provides a valid independent test. Any unit-circle root of its real polynomial would be a root of its reversal and hence a root of the reduced polynomial. Given a zero-free reduced image this excludes boundary roots first. The strict comparison of leading and constant coefficients then justifies Rouché inside the circle. Dropping a leading coefficient cancelled in the reduction preserves the polynomial exactly.

## Rechecking every finite order and the tail

The coefficient of $u^{p-1}$ in $G'/G=(P'Q-PQ')/(PQ)$ is $H_p=k^p\kappa_p/(p-1)!$. I computed this ratio directly by polynomial convolution and integer power-series division after checking the common scale. This gives an independent comparison with the Newton identities used by the first implementation, including the $j=d$ transition and all $j>d$ orders. Every finite test meets $k\le H_p\le2k$.

Exactly $2k-1$ denominator factors have reciprocal pole 1. They come from the two boundary axes of the published denominator array and have one common factor at the origin of that index array. The remaining reciprocals lie in $(0,1)$. If their maximum is $q$, the error from $2k-1$ is at most $\#\{\alpha<1\}q^p+dR^{-p}$. I independently verified that each printed cutoff is the first integer making this bound strictly less than 1. It then remains so for every higher order. Since $k\ge2$, the resulting interval $(2k-2,2k)$ implies the stated bounds. Rank one follows directly from its exponential law.

The earlier [square-disk analysis](../FINITE_SQUARE_ORIGIN.md) already identifies the first square zero and its isolation for $3\le k\le20$. The exact finite-order inequalities and the resulting two-sided bounds for every order are the additional results tested here. The original problem and recurrence are due to Wästlund. [Wästlund, Proposition 9, equation (41), and the addendum to Conjecture 10](https://arxiv.org/html/2602.07563v1#S4.SS2)
