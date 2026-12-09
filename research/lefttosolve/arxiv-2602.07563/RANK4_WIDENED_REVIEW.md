# Independent review of the rank-four closed-disk certificate

**The rank-four recurrence numerator is zero-free on the closed normalized disk of radius $43/40$, for every real $m,n\ge4$.** The independent calculation agrees with every coefficient digest and every constant term in `WIDENED_CERTIFICATE.json`.

Let $N(m,n,z)$ be the cleared numerator in `ALGEBRA_BRIDGE.md` and $u=4z/(mn)$. Write $r=43/40$, $M=m-4$, and $D=n-4$. The transformed polynomial before dividing out its positive integer content is

\[
 T(M,D,s)=\frac{160^6}{(mn)^4}(s+1)^6
 N\!\left(m,n,\frac{43mn}{160}\frac{s-1}{s+1}\right).
\]

## Exact reconstruction

The division-free rank-four array gives a numerator with 273 nonzero monomials $m^i n^j z^k$. Forward and backward elimination agree. Every monomial satisfies $0\le k\le6$, $4\le i+k\le10$, and $4\le j+k\le10$. Thus $T$ is an integer polynomial of degree at most six in each of $M,D,s$.

An independent evaluation uses the backward death queue. At stage $i$, let $F_{i,h}$ be the transform of the remaining cost when the population is $h$. Set
\[
 F_{i,h}=\frac{(m-i)F_{i+1,h+1}+hF_{i,h-1}}
 {m-i+h-zh/(n-4+i)}.
\]

The term multiplied by $h$ vanishes at $h=0$. A finite stage-four departure ends the chain with transform one. For $i=m=4$, all remaining particles die in the last stage and $F_{4,h}=(1-z/n)^{-h}$. The value at entry is $F_{1,1}$. Multiplying by the ten original pole factors gives the cleared numerator at the sample point.

The audit evaluated this queue exactly at all $7^3=343$ triples with $M,D,s\in\{0,1,\ldots,6\}$. All denominators were nonzero. Tensor Lagrange interpolation recovered the complete polynomial from these values because each coordinate degree is at most six. The integer content of its seven coefficient polynomials is four.

## Hurwitz determinants and boundary orientation

After division by four, write $T/4=a_0s^6+a_1s^5+\cdots+a_6$. The audit computed all six leading Hurwitz determinants by cofactor expansion of the matrix with zero-based entries $H_{ij}=a_{2j+1-i}$, taking coefficients with indices outside $0,\ldots,6$ to be zero. The certificate generator instead uses fraction-free Routh elimination. Both methods give the same seven polynomials for $a_0,\Delta_1,\ldots,\Delta_6$.

The seven monomial counts are $49,49,169,361,625,961,1369$. All 3,583 stored coefficients are strictly positive and each polynomial contains its constant term. Evaluating at $M,D\ge0$ gives strict positivity of the leading coefficient and all six determinants, including when $M=0$ or $D=0$. The Hurwitz criterion places every root of the transformed polynomial in the open left half-plane. [Hurwitz’s original paper](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0046/LOG_0026.pdf)

For $u\ne r$, the inverse transformation gives

\[
 s=\frac{r+u}{r-u},\qquad
 \operatorname{Re}s=\frac{r^2-|u|^2}{|r-u|^2}.
\]

Thus $|u|\le r$ places $s$ in the closed right half-plane, where the transformed polynomial is nonzero. At the exceptional point $u=r$, its leading coefficient is $160^6N(m,n,rmn/4)/(4(mn)^4)>0$, giving the same conclusion. The original rational transform has pole factors on the widened disk. The result proved here applies to its numerator throughout that disk.

The exact Python audit is recorded in `rank4-widened-independent.json`. The review establishes the fixed rational radius and leaves the sharp-radius calculation to the separate proof.
