# Independent review of the polynomial-height argument

This is a review of the frozen `search2/original-polynomial-range` packet.
It proves a necessary restriction for the original disjoint-interval problem,
not a complete solution. For every fixed real A>0 there are only finitely many
triples n>=0, k>=1, m>=n+k with m<=k^A and M(m,k) dividing M(n,k).
The finite exceptional triples have not been enumerated. In particular this
statement does not classify a fixed length at arbitrarily large height.

## Arithmetic argument

If infinitely many triples existed for a fixed A, their lengths would tend
to infinity after passage to a subsequence: bounded k bounds m and then n.
Baker--Harman--Pintz's prime-interval theorem forces the later prime-free
block to have k<=(2m)^0.525, hence m>k^(3/2) eventually. Endpoint equality
causes no problem: the contradiction only uses a strict larger interval.

At every prime-power level the product/LCM defect of s consecutive integers
has excess count between max(0,floor(s/q)-1) and floor((s-1)/q).
Consequently s!/lambda_s divides the defect, which divides (s-1)!.
One-way LCM divisibility therefore bounds the ratio of the two products
by lambda_k/k<3^k. It follows that n+k>m/3, and n>m/4 eventually.

For a fixed opposite-sign frequency, write D=vm-un with positive coprime
u,v. If u>=2, retain later entries congruent to 1 modulo u. Primes dividing
u are absent, and all other prime powers cycle with unit step along the
selected progression. Its product/LCM defect divides (s-1)!, where
s=k/u+O(1). The selected LCM exceeds (m/k)^s. For u=v=1 use all entries.
Every maximal prime power has an earlier owner and divides a nonzero
vB-uC. Nonzero follows modulo u in the progression case and from disjointness
in the diagonal case. The full difference interval contains exactly
S=(u+v)(k-1)+1 integers, including possible zero.

When zero lies in this interval, the LCM of the nonzero absolute values
divides lambda_S. Otherwise its LCM divides lambda_S*binomial(T,S), where
T is the maximum absolute value. Thus it is at most
[C_uv(1+abs(D)/k)]^((u+v)k). Comparison with the selected progression proves
abs(D)>k^(1+eta_uv) eventually for a fixed positive eta_uv. Equal-sign
frequencies, zero coefficients and u=1,v>=2 are already large. This argument
requires only each fixed frequency in turn, not an exponent uniform over
all integer frequencies.

## Analytic estimate

The primary texts were independently opened and checked: Heath-Brown,
Theorem 1, arXiv:1601.04493, page 3; Liu--Wu--Yang, Lemma 2.2,
arXiv:2105.10844, pages 2--3. The derivative estimate's third factor is
(N^r*lambda)^(-2/(r^2*(r-1))). The Vaughan decomposition has two type-I
sums with m<=P^(1/3), and two type-II sums with both variables in
(P^(1/3),P^(2/3)]. The logarithmic type-I weight is included.

For the unweighted reciprocal phase on a subinterval of [M,2M], take
r>4(D+2), r>=3, with P^(1/4)<=M<=2P and P^beta<=abs(C)/M<=P^D.
Its r-th derivative has fixed-comparability size lambda~F/M^r, hence
lambda<<P^(-2). A subinterval of fewer than M*P^(-theta) terms is trivial,
where theta=min(1/16,beta/(4r)). On any other subinterval,
N>=P^(1/4-theta) and N^r*lambda>>P^(beta-r*theta).
All three derivative-test terms save a fixed power; choose its epsilon
after these parameters. Translating the first integer to 1 changes the
derivative comparison by a fixed factor only. Endpoints add at most one term.

In type I, M=P/m and F=abs(T)/P, and partial summation handles log n.
In type II, dyadic M,N are comparable to powers between P^(1/3) and
P^(2/3); in particular their lower endpoints exceed P^(1/4) eventually.
Cauchy--Schwarz leaves phase T(1/n1-1/n2)/m on one interval in m.
There are O(N+N^2*P^(-gamma/2)) close ordered pairs. On all others, the
phase size is between P^(gamma/3) and P^B after absorbing fixed dyadic
constants. The coefficient epsilons can be chosen below the resulting
fixed saving. Both logarithmic block counts and prime-power removal,
O(sqrt(P)*log(P)^2), are absorbed. This verifies the uniformity claimed
in the companion note for every subinterval and fixed polynomial range.

## Prime witness and scope

Take primes 2k<p<=3k and the torus points ({-m/p},{-n/p}), weighted by log p.
The prime number theorem gives total mass k+o(k). Every fixed nonconstant
Fourier coefficient tends to zero by the arithmetic separation and the
uniform reciprocal-prime estimate. Weak convergence to area then assigns
limiting mass 1/64 to (1/8,1/4) x (5/8,3/4). Its boundary has area zero.
A prime in this rectangle divides a later entry: its least positive
offset is below p/4<=3k/4. Its earlier offset exceeds 5p/8>k, so it divides
no earlier entry. This contradicts one-way LCM divisibility.

The root actually reran the frozen integer controls, obtained byte-identical
stdout and empty stderr, and verified the source hashes before and after.
The controls cover 81,366 rectangle residue pairs, 28,140 selected
progressions and projected intervals, including 24,587 nonunit transfers.
They check implementation details; the unbounded theorem rests on the
symbolic proof and the cited analytic theorems. No numerical threshold,
Lean formalization, original completion or novelty claim is inferred.

Primary sources:

* https://arxiv.org/pdf/1601.04493
* https://arxiv.org/pdf/2105.10844
* https://doi.org/10.1112/plms/83.3.532
* https://doi.org/10.1215/ijm/1255631807
