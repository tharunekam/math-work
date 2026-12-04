# Two-base coset intersection: a cubic-loglog conservative conductor

Ordinary mathematical advance toward the pointwise lower-deviation route, not a new Lean theorem or a solution to OeisA308734.conjecture.

## 1. Elementary unequal-order intersection estimate

Let p be an odd prime. Let h,j divide p-1, h>=j, and let alpha,beta be nonzero elements of F_p. Write N for the number of x in F_p with x^h=alpha and (1-x)^j=beta. Necessarily x is neither 0 nor 1, and N<=j. We prove the uniform bound

\[
  \frac{N}{hj}\le 6j^{-4/3}+p^{-3/4}. \tag{1}
\]

For j<8, the trivial bound 1/h<=1/j suffices. Otherwise set t=floor(j^(1/3))>=2, A=t^2, T=floor(2t^2/3). First suppose

\[
 (t-1)j+A-1<p. \tag{2}
\]

Consider the t^4 coefficients of the polynomial

\[
 \Psi(X)=\sum_{0\le a<A,\ 0\le b,c<t}
       \lambda_{abc}X^{a+bh}(1-X)^{cj}.
\]

The displayed polynomials are linearly independent over F_p. Indeed group by b, and choose the least b with nonzero coefficient block Q_b(X)=sum_{a,c} lambda_{abc} X^a(1-X)^{cj}. With Z=1-X, Q_b becomes a sum of blocks Z^{cj} times polynomials in Z of degree at most A-1. Since A<=j, the supports of those blocks are disjoint; the change from powers of X to powers of Z is invertible within each block. Hence Q_b is nonzero, with at most At=t^3 monomials and degree less than p by (2).

A nonzero polynomial of L nonzero monomials with distinct exponents in [0,p-1] has multiplicity at Z=1 at most L-1. Otherwise the first L derivatives at 1 give a homogeneous linear system with a falling-factorial Vandermonde matrix, invertible because the exponents are distinct modulo p. Thus Q_b has multiplicity at X=0 less than t^3<=j<=h. Factoring X^{bh} from Psi, all later b blocks are divisible by X^h and cannot cancel Q_b. This proves independence, even if the full Psi has degree at least p.

For each ell=0,...,T-1, multiply the ell-th ordinary derivative of each monomial by X^ell(1-X)^ell. Factoring out X^{bh}(1-X)^{cj} leaves a polynomial of degree at most a+ell: the Leibniz terms, with falling factorial coefficients and zero terms omitted, are multiples of X^{a+ell-i}(1-X)^i for 0<=i<=ell. At any solution, replace the factored powers by alpha^b beta^c. Requiring the resulting polynomial in X to be identically zero costs at most A+ell homogeneous linear equations. In total,

\[
 TA+T(T-1)/2 < t^4,
\]

since T<=2t^2/3. There is a nonzero coefficient vector satisfying every equation. By the independence just proved Psi is nonzero. At each solution the normalized derivatives vanish, so the ordinary derivatives do too. Since T<p, all these factorials are invertible and each solution is a root of multiplicity at least T. Consequently

\[
 NT\le \deg\Psi\le(t-1)(h+j)+A-1\le 2th.
\]

Here t^2-1<=2h, and T>=t^2/2 for every t>=2. It follows that N/(hj)<=4/(tj)<=6/j^(4/3), since j^(1/3)<t+1<=3t/2.

If (2) fails, then p<=(t-1)j+t^2-1<=tj<=j^(4/3), so the trivial bound N/(hj)<=1/j<=p^(-3/4) suffices. This proves (1). The proof is a direct Stepanov-type polynomial construction for unequal orders and arbitrary cosets, not an assumption of equidistribution. It requires no estimate for character sums. The use of characteristic p is only the sparse-polynomial multiplicity test and the factorials of order <T.

## 2. Physical exponent rectangles

Use the same primitive phases, square dyadic coefficients u,v in {1,4,16}, positive lengths B,D, and admissible shapes as in squarefree-conservative-baseline.md. Let K be the total multiset size, and let W=8 times the product of odd primes <=y. For inert p>3 set

\[
 h_p=\operatorname{ord}_p(9),\quad j_p=\operatorname{ord}_p(25),
 \quad m_p=\min(h_p,j_p).
\]

For a full pair of exponent periods, the fraction of cells with p dividing n-u9^b-v25^d is at most

\[
 f_p=6m_p^{-4/3}+p^{-3/4}. \tag{3}
\]

If n=0 modulo p the fraction is zero: both terms are nonzero squares and -1 is not a square at an inert prime. Otherwise divide the equation by n, put x=u9^b/n and 1-x=v25^d/n, and use (1), exchanging the two variables if necessary. Each valid x determines a unique pair of exponent classes modulo their respective orders, and the two cosets are the roots of x^{h_p}=(u/n)^{h_p}, (1-x)^{j_p}=(v/n)^{j_p}. This justifies the denominator h_p j_p. Both bases are units since p is inert and p>3.

For a physical rectangle of size BD, every residue-class pair occurs at most ceil(B/h_p)ceil(D/j_p) times. Therefore its actual collision fraction H_p/(BD) is at most

\[
 (1+h_p/B)(1+j_p/D) f_p \le F_y f_p,\qquad
 F_y=(1+y/B)(1+y/D). \tag{4}
\]

The factor F_y explicitly retains the incomplete-period error. There is no multiplication of average local factors across primes.

## 3. Summing the order losses

For each integer m>=1 the primes with m_p=m divide (9^m-1)(25^m-1), since at least one order equals m. The sum of their logarithms is at most m log 225. Use the elementary Chebyshev estimate theta(y)<=3y already proved in squarefree-conservative-baseline.md. With L=floor(sqrt(y)), split the weighted sum at m_p=L:

\[
\begin{aligned}
 \sum_{3<p\le y,\ p=3\bmod4}\frac{\log p}{m_p^{4/3}}
 &\le \log(225)\sum_{m\le L}m^{-1/3}+3y/y^{2/3}\\
 &\le 12y^{1/3}.
\end{aligned}
\]

The small-order term uses sum_{m<=L}m^(-1/3)<=3L^(2/3)/2 and log(225)<6. For the other term m_p>L implies m_p>sqrt(y). Partial summation, or the identity p^(-3/4)=y^(-3/4)+(3/4) integral_p^y z^(-7/4) dz, also gives

\[
 \sum_{p\le y}\log p\,p^{-3/4}\le12y^{1/4}.
\]

Since log(p+1)<=2 log p and y>=3, (3)-(4) now give the uniform bound

\[
 \sum_{3<p\le y,\ p=3\bmod4}\frac{H_p}{BD}\log(p+1)
 \le 168 F_y y^{1/3}. \tag{5}
\]

## 4. Improved unconditional conservative center

Apply the already proved common-offset arithmetic-geometric mean inequality (4) of squarefree-conservative-baseline.md to each actual shape. At 3 the penalty is at most log 4. The split-prime factors have product >=1/y and the inert baseline factors exceed one. The factor at modulus 8 is 2. Using (5) and averaging across the actual multiset of shapes proves

\[
 \boxed{\mathcal D_W(n)\ge
       \frac{1}{2y}\exp(-168(1+y/B)(1+y/D)y^{1/3}).} \tag{6}
\]

This improves the power of the conductor loss from sqrt(y) to y^(1/3) when B,D>=y. It is uniform in the integer n and primitive dyadic phase; the constant is intentionally conservative. It does not require regular (non-Wieferich) primes, independent local factors, or infinite exponent periods.

For the physical grid of bilinear-pointwise.md, B,D are comparable to log X, the offsets are <=X^eta with fixed 0<eta<1/2, and K is comparable to (log X)^2. Fix 0<delta<1 and take

\[
 y=(\delta\log\log X/1344)^3.
\]

For sufficiently large X, y>=3 and y<=min(B,D), F_y<=4, so 168 F_y y^(1/3)<=(delta/2)log log X. The loss log(2y) is o(log log X). Thus the lower bound in (6) is at least (log X)^(-delta) eventually. Also log W<=log 8+3y=o(log X). The translated annulus estimate of exceptional-set-route.md applies uniformly and gives the actual progression mean mu_alpha = pi K D_W(alpha)(1+O(W/sqrt(X))). Hence

\[
 \mathcal B_X=\frac{\pi K}{8y}\exp(-168F_y y^{1/3})
\]

is positive, at most half the actual mean eventually, and grows at least as a constant times (log X)^(2-delta). The cutoff is now a constant times (log log X)^3, rather than a constant times (log log X)^2. Constants here are asymptotic, not a practical finite bridge.

## 5. Exact remaining gap

Squarefree local norm counts are positive even for residuals having inert-prime valuation one. Neither (1) nor (6) rules out a genuine zero of T(n)=sum_s r_2(n-s). A uniform lower-deviation argument against the conservative center, or a joint central-box intersection proof, still has to be supplied. No new interval of actual representations is certified by these results. No complete proof, disproof, official checker verdict, or submission is claimed. The ten prior accepted auxiliary declarations are untouched.

The accompanying exact arithmetic replay tests the new coset-count bound, integer parameter inequalities and several nontrivial general-subgroup instances, not the root conjecture. A separate same-run proof audit is included; no independently staffed research agent was available.
