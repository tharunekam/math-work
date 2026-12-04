# Unit modular circles: explicit height bound and square-root-scale obstruction

New ordinary mathematics for the central-box route in MIXED_PHASE_DESCENT.md; not a Lean declaration, proof of the full conjecture, or range verification.

## Uniform upper bound

For M=3^e 5^f, e,f>=1, and R a unit modulo M, define
\[
 H_M(R)=\min_{x,y\in\mathbb Z,\ x^2+y^2\equiv R\pmod M}\max(|x|,|y|).
\]
Then H_M(R)<ceil(11 M^(3/4)). This improves the trivial centered height M/2, not to the required scale sqrt(M).

Write e_m(t)=exp(2 pi i t/m) and S_m(h,k;R)=sum of e_m(hx+ky) over x^2+y^2=R mod m. At m=p^a, p=3 or 5, every unit norm point has a unit coordinate. Lifting to the next power imposes one nondegenerate linear equation on two new digits, so each point has exactly p lifts. The initial counts are p-chi_4(p), by the finite-field norm at 3 and linear factorization at 5.

Suppose h or k is a unit. For a=2t, t>=1, split x=x_0+p^t u, y=y_0+p^t v, with base pairs modulo p^t and upper digits modulo p^t. The base norm must equal R mod p^t; the remaining equation is
\[
 2x_0u+2y_0v=(R-x_0^2-y_0^2)/p^t\bmod p^t.
\]
The additive character sum on this affine line vanishes unless (h,k) is a scalar multiple of (x_0,y_0) modulo p^t, and otherwise has absolute value p^t. Indeed solve for the coordinate with unit coefficient and sum on the free cyclic kernel. The scalar is a unit and its square is (h^2+k^2)/R mod p^t, so there are at most two choices by simple roots modulo p and unique lifting. Each determines the base pair. Thus |S_{p^(2t)}|<=2p^t.

For a=2t+1, t>=1, use base pairs modulo p^(t+1) and upper digits modulo p^t. The base norm is correct mod p^(t+1). The same affine-line cancellation requires the reduction of the base pair modulo p^t to be one of at most two stationary pairs. Each has p norm lifts to p^(t+1); consequently |S_{p^(2t+1)}|<=2p^(t+1). For a=1 the trivial p+1 bound suffices. In all cases the primitive bound is 2 sqrt(p) p^(a/2).

For arbitrary h,k put g=min(a,v_p(h),v_p(k)), with v_p(0)=infinity. If g<a the character factors through p^(a-g), with p^g lifts per norm point, so dividing frequencies by p^g gives |S_{p^a}|<=2 sqrt(p) sqrt(p^a p^g). For g=a the total norm count satisfies the same inequality. CRT factors the sums with local unit multipliers on both frequencies, hence
\[
 |S_M(h,k;R)|\le16\sqrt M\sqrt{\gcd(M,h,k)}. \tag{1}
\]
Here 4 sqrt(15)<16. This elementary stationary phase estimate includes imprimitive frequencies.

### Triangular smoothing

For integer 1<=H<=M/2 let I be the indicator of 0,...,H-1 modulo M and w=I*I^-/H, I^-(x)=I(-x), using unnormalized convolution. Then w is nonnegative and supported on centered |x|<H. Its unnormalized Fourier coefficients are H^(-1)|sum_{j=0}^{H-1} e_M(hj)|^2>=0, with coefficient H at zero. For g|M put Q=M/g and let A_g be the sum of nonzero coefficients whose frequencies are multiples of g. Orthogonality gives
\[
 H+A_g=(Q/H)\sum_{i\bmod Q}c_i^2,\quad c_i=\#\{0\le j<H:j=i\bmod Q\}.
\]
Writing H=lQ+r, 0<=r<Q, the counts equal l or l+1 (r of the latter), so A_g=r(Q-r)/H<=Q. This exact alias identity avoids logarithmic losses.

Let C_H(R)=sum of w(x)w(y) over the norm circle. Its zero Fourier term is (16/15)H^2/M, because the unit-circle size is 16M/15. In the remaining terms apply (1), bound sqrt(gcd(M,h,k)) by the sum of sqrt(g) over common divisors g|M,h,k, and use the nonnegative coefficients. This yields
\[
\begin{aligned}
 |C_H(R)-(16/15)H^2/M|
 &\le {16\sqrt M\over M^2}\sum_{g|M}\sqrt g(2HA_g+A_g^2)\\
 &\le16\sqrt M\left({2H\over M}\sum_{g|M}g^{-1/2}+\sum_{g|M}g^{-3/2}\right)
 <112\sqrt M .
\end{aligned}
\]
The two divisor sums are bounded by products of geometric series over 3 and 5, respectively less than 5 and 2; 2H/M<=1. Take H=ceil(11 M^(3/4)). If H<=M/2 the main term exceeds 129 sqrt(M), so C_H(R)>0. Otherwise any norm point has centered coordinates at most (M-1)/2<H. This proves the bound.

## Quantitative CRT obstruction

Let M=15^h. Let s_1,...,s_K be distinct integers in [0,M/8], all coprime to 15, prescribed independently of n. For J>=0 choose K(J+1) distinct primes q_{i,j}>5 congruent to 3 modulo 4, indexed by 1<=i<=K, 0<=j<=J. If
\[
 P=120\prod_{i,j}q_{i,j}^2<M/12,
\]
there exists n in [M/4,M/3] with n=15 mod120 such that all R_i=n-s_i are units modulo M and
\[
 H_M(R_i)\ge\sqrt{(J+1)M/2}. \tag{2}
\]
Impose n=15 mod120 and n=s_i-jM+q_{i,j} mod q_{i,j}^2. The moduli are pairwise coprime and the interval length exceeds P. Each R_i is in [M/8,M/3] and coprime to 15. Every nonnegative norm congruent to R_i modulo M is R_i+jM for j>=0. For 0<=j<=J, this integer has exact q_{i,j}-valuation one, impossible for a binary norm. Thus x^2+y^2>=R_i+(J+1)M>(J+1)M, proving (2).

For example K=1 and s_1=34=9+25 (allowed class-7 shift). The standard prime number theorem in the fixed residue class 3 mod4, already used in REQUIRED_OFFSET_HEIGHT.md, bounds the L-th such prime above 5 by O(L log(2L)). If L=K(J+1)<=log M/(8 log log M), choosing the first L primes makes log P <= (2+o(1))L log L+O(1) <= (1/4+o(1))log M. In particular (2) holds for sufficiently large M with this budget. For K=1 take J+1=floor(log M/(8 log log M)); along all sufficiently large powers M=15^h there is n in the stated interval for which H_M(n-34) >> sqrt(M log M/log log M). No uniform O(sqrt(M)) individual-circle height bound exists, even on n=15 mod120 with M>2n and an allowed shift. The finite CRT statement is elementary; the asymptotic uses only the stated classical prime estimate.

## Remaining obligation

This gives an explicit unconditional sublinear upper height and a quantitative obstruction to the natural square-root scale for individual circles and small preselected families, with M comparable to n. The multi-wrap CRT construction is distinct from the earlier fixed-cutoff offset certificate and recurrence enumeration. It does not block the whole physical grid, of order (log M)^2 cells, or an adaptive family. It does not disprove the conjecture. The upper height cannot force the norm to equal n-s rather than a later wrap. Summing the Fourier estimate over shifts gives the same error/main ratio; the requisite square-root intersection must genuinely exploit the joint shift family. The generation-2 conservative baseline and missing uniform lower-deviation estimate remain unchanged. IN_PROGRESS, no new Lean check or root submission.
