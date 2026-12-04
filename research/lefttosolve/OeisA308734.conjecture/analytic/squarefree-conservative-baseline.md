# Unconditional squarefree-conductor baseline on the physical grid

## The new bound

Use the physical exponent grid of [bilinear-pointwise.md](bilinear-pointwise.md): fix a primitive class r modulo 8 (r in {1,2,3,5,6,7}), positive integers B,D, and a nonempty collection of shapes (u,v) in {1,4,16}^2 for which r-u-v is 1,2 or 5 modulo 8. For each shape use all 1<=b<=B, 1<=d<=D, with offset s=u9^b+v25^d. Count the grid as a multiset, of size K. Let
\[
N_m(t)=\#\{(x,y)\bmod m:x^2+y^2\equiv t\pmod m\},
\qquad
\mathcal D_W(n)=\frac1K\sum_s\frac{N_W(n-s)}{W}.
\]
For real y>=3 take the squarefree odd conductor
\[
W=8\prod_{3\le p\le y}p
\]
(the product is over primes). Then for every integer n in the chosen primitive class,
\[
\boxed{\displaystyle \mathcal D_W(n)\ \ge\ \frac1{2y}\exp(-16\sqrt y-6y/B).}
\tag{1}
\]
This is an unconditional lower bound on a finite physical-grid density, without assuming that the exponent intervals contain complete periods, without an independence assumption on their prime conditions, and without any non-Wieferich hypothesis. It concerns squarefree precision at odd primes; it does NOT certify even inert-prime valuations at those primes.

More generally, for any finite set P of odd primes and W=8 product(P), write h_p=ord_p(9) for p>3, p inert (p=3 modulo 4). Then
\[
\mathcal D_W(n)\ge
2\prod_{p\in P}(1-\chi_4(p)/p)
\exp\left(-\mathbf1_{3\in P}\log 4
-\sum_{\substack{p\in P,\ p>3\\p\equiv3\ (4)}}\log(p+1)(1/h_p+1/B)\right).
\tag{2}
\]
The corresponding bound using 25 and D in place of 9 and B also holds for the primes p>3 in this sum. Thus either base can be used, or the smaller of the two fiber bounds can be used prime by prime.

## Proof

First fix one shape, so the grid has BD cells. At modulus 8, each residual is 1,2 or 5 modulo 8 and has exactly 16 ordered square-root pairs, giving local density 2. At an odd split prime p=1 modulo 4, the invertible change of variables x+iy,x-iy (i^2=-1 modulo p) gives p-1 ordered pairs for nonzero t and 2p-1 for t=0. At an inert prime p=3 modulo 4, the norm from the quadratic finite field has p+1 preimages of each nonzero value and only one preimage of zero. Hence for each actual offset, CRT gives
\[
\frac{N_W(n-s)}W\ge 2\prod_{p\in P}(1-\chi_4(p)/p)
\prod_{\substack{p\in P,\ p\equiv3\ (4)\\p\mid n-s}}\frac1{p+1}.
\tag{3}
\]
Every factor here is positive; in particular, a residual divisible by p is not discarded at squarefree precision.

Let H_p be the number of cells in this shape with p dividing n-s. Apply the arithmetic-geometric mean inequality to the BD positive penalties in (3); the product of all their penalties is exactly product over inert p of (p+1)^(-H_p). It follows that
\[
\frac1{BD}\sum_{b,d}\frac{N_W(n-u9^b-v25^d)}W
\ge 2\prod_{p\in P}(1-\chi_4(p)/p)
\exp\left(-\sum_{p\in P,\ p\equiv3\ (4)}\frac{H_p}{BD}\log(p+1)\right).
\tag{4}
\]
This does not factor the average of the local densities across primes. It uses the geometric mean of their common-offset product instead.

For p=3 the fraction is at most one. For p>3 inert, fix d. The congruence u9^b=n-v25^d modulo p prescribes either no b or exactly one class of b modulo h_p, since u is a unit. Any interval of B integers contains at most ceil(B/h_p) members of that class. Therefore H_p/(BD)<=1/h_p+1/B. Both 9 and 25 are units at these primes, so the same reasoning with d fixed as the varying variable gives the symmetric estimate. Substituting in (4) proves (2), uniformly in n and in the shape. The multiset average over shapes preserves the bound.

For the full prime cutoff, it remains to bound the order-weighted loss. For each integer t>=1 the distinct primes of order t divide 9^t-1. Consequently their logarithms sum to at most t log 9. Write theta(y)=sum_{p<=y} log p. The elementary binomial-coefficient argument gives theta(y)<=3y for y>=2: primes m<p<=2m divide binom(2m,m)<=4^m, and summing the resulting bound on dyadic intervals up to the first power of two at least y gives theta(y)<=4y log 2<3y. Since log(p+1)<=2 log p, split at H=ceil(sqrt y) to get
\[
\begin{aligned}
\sum_{\substack{3<p\le y\\p\equiv3\ (4)}}\frac{\log(p+1)}{h_p}
&\le 2H\log 9+\frac{2\theta(y)}{H}\\
&\le 16\sqrt y\qquad(y\ge3),\\
\sum_{\substack{3<p\le y\\p\equiv3\ (4)}}\frac{\log(p+1)}B
&\le 6y/B .
\end{aligned}
\]
For the numerical constant in the first line use log 9<3, H<=sqrt y+1, and 12sqrt y+6<=16sqrt y when y>=3. No distribution theorem for multiplicative orders is needed. Finally the split-prime factors in (2) have product at least
\[
\prod_{j=2}^{\lfloor y\rfloor}(1-1/j)=1/\lfloor y\rfloor\ge 1/y.
\]
All inert baseline factors exceed one, and the loss from 3 is at most 1/4. Combining these inequalities proves (1). QED.

## Conservative lower center at a larger feasible cutoff

Now take X<=n<2X, a fixed eta in (0,1/2), B,D comparable to log X, and the above shapes with all offsets s<=X^eta as in bilinear-pointwise.md. Thus K is comparable to (log X)^2. Define T(n)=sum_s r_2(n-s), with signed ordered r_2 and the actual grid held fixed throughout this dyadic interval. Fix any 0<delta<1 and take
\[
y=(\delta\log\log X/32)^2
\]
for sufficiently large X that y>=3. Then log W<=log 8+3y, so W=X^{o(1)}. Estimate (1) gives, uniformly for all primitive n,
\[
\mathcal D_W(n)\ge (\log X)^{-\delta}
\]
for all sufficiently large X: the square-root loss is (delta/2)log log X, the 6y/B loss tends to zero, and the factor 1/(2y) costs only O(log log log X) in its logarithm.

For an actual progression I_alpha={X<=n<2X:n=alpha mod W}, where alpha is in the primitive phase, let mu_alpha be the mean of T(n) there. The annulus count in [exceptional-set-route.md](exceptional-set-route.md) gives
\[
\mu_\alpha=\pi K\mathcal D_W(\alpha)(1+O(W/\sqrt X))
\]
uniformly. To recall why the relative error is valid, a translated lattice class modulo W has pi X/W^2+O(sqrt X/W+1) points in the annulus X-s<=x^2+y^2<2X-s; its area is pi X regardless of s. Sum over the N_W residue pairs and over the actual offsets, then divide by X/W+O(1). The errors are relative to the same positive counts. Our W satisfies W/sqrt X=o(1).

In particular the explicit positive center
\[
\mathcal B_X=\frac{\pi K}{8y}\exp(-16\sqrt y-6y/B)
\tag{5}
\]
is at most half the actual progression mean on every primitive progression for all sufficiently large X. It is uniformly at least a positive constant times (log X)^{2-delta}. It is computed without evaluating T(n) and is deliberately below the mean. The general bound (2) also permits a selected finite prime set, with cost controlled by the order-weighted sum, rather than all primes up to y.

This establishes a noncircular conservative finite-conductor baseline at a cutoff of order (log log X)^2, compared with the previous sufficient cutoff of order log log X for the regular-prime, full-period lifting construction. It covers all primitive classes at once. The price is squarefree precision instead of exact parity of the inert valuations; the new bound is a lower bound for a progression mean, NOT for the true statistic at an individual n. In particular it is not a lower bound for the unweighted offset count H(n). Nor does it contradict the omitted-prime lower-tail obstruction centered at the actual mean.

## Exact remaining obligation

The positive lower-deviation route now has an explicit unconditional candidate center (5) of growing size. To finish this route one would still need, for every sufficiently large X and each primitive class, an estimate such as
\[
\sum_{\substack{X\le n<2X\\n\equiv r\ (8)}}(1-T(n)/\mathcal B_X)_+^{2k}<1
\]
with k of order log X/log log X, or another pointwise argument excluding zeros. A zero contributes exactly one to this sum. No such estimate is proved here. In particular no inference from finite local positivity to true binary norm positivity is valid. An effective all-input threshold and finite bridge would also be required. The full registered target remains IN_PROGRESS.

The finite independent arithmetic checker and its exact output accompany this note. They check the local ingredients and geometric-penalty inequality, not the missing lower-deviation theorem or a new range of Sun representations.
