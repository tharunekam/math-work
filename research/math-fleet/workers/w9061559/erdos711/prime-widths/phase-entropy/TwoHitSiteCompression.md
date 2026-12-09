# Two-hit site compression: polynomially small prime-phase failure at linear width

Written elementary result, not Lean or stock acceptance. This strengthens SeedCompressionPrimeTail.md for rows confined to a common window; it uses two sampled *sites* rather than exposing seed rows. It permits adaptive placements and shared large-prime groups. It does not establish worst-case expansion.

## 1. Finite model and deterministic certificate

Let P,R,k,W be positive integers, k>=2, R>=1, W<=P^2. Let N distinct primes p in (P,2P] have independently uniform phase variables c_p modulo p. In a window I of W consecutive integer sites (use relative coordinates), each group p has at most R labelled rows, each a k-element subset of the phase class c_p. The rows can be chosen adaptively depending on ALL phases; no distribution or independence for their placements is needed. More generally any rows having at least k eligible sites may be truncated. A deficient subfamily has m rows with union size s<m. Write g for the number of represented prime groups, so s<Rg (indeed s<m<=Rg). Select any one of its rows per represented group.

For integer 0<=a<=k put x=a/k and
    f = R*x + 2*(1-x)^k + k*x*(1-x)^(k-1).
There exists T subset I with |T|<=floor(g*f) such that every represented prime group has at least two sites of T in its phase class. In fact T can be chosen inside the deficient union. Sample each union site independently with probability x. For each selected representative with Y sampled sites add max(2-Y,0) distinct unsampled sites of that row (or skip redundant additions). Its expected deficit equals 2 Pr(Y=0)+Pr(Y=1)=2(1-x)^k+k*x*(1-x)^(k-1). The expected final size is at most s*x+g*(f-R*x)<=g*f. Some outcome meets the bound, by integrality. This proof works also at x=0 or 1.

A pair of distinct representative rows from different groups has at most one common site: a difference of two common sites would be divisible by pq>P^2>=W, whereas its absolute value is below W. If h(v) counts selected representatives through v, then
    (g*k)^2 <= s sum_v h(v)^2 <= s*g*(k+g-1) < R*g^2*(k+g-1).
Consequently every deficient family has
    g >= g0 := max(1, floor(k^2/R-k+1)+1).                       (1)
In particular g0>N excludes failure deterministically.

## 2. Exact probability bound without enumerating row placements or cofactor selections

For each fixed T of t sites write C_p(T) for the number of residue classes modulo p having at least two members of T. Each such class has a witnessing unordered pair. The difference of a pair of distinct window sites has at most one prime divisor in (P,2P], since W<=P^2. Thus
    sum_p C_p(T) <= binom(t,2).                                (2)
The variables indicating that c_p belongs to one of these classes are independent with probabilities C_p(T)/p. The chance that at least g of them occur is at most their g-th elementary symmetric sum, and hence at most
    (sum_p C_p(T)/p)^g / g! <= (binom(t,2)/P)^g / g!.
The first inequality follows by expanding the g-th power, which contains g! copies of each distinct-index product and only nonnegative extra terms.

Let t_g=min(W,floor(g*f)). Pad the certificate from section 1 arbitrarily to size t_g, preserving every two-hit property. A union bound over all subsets of I of exactly that size gives, for the event H_g that there is a deficient subfamily involving exactly g groups,
    Pr(H_g) <= min(1, binom(W,t_g)*binom(t_g,2)^g/(P^g*g!)).    (3)
It vanishes for g<g0, g>N, or t_g<2. The finite formula needs neither a prime-number estimate nor enumeration of possible rows. In particular it is valid for fixed phase-dependent placement rules and even adversarial choice of rows after all phases are known.

## 3. Explicit analytic corollary

Assume W>=N, 0<f<=1/2, and define
    B=(e/2)*f^2*(e*W/(P*f))^f.
If B<=1/4, then for 1<=g<=N<=P,
    Pr(H_g) <= [ (1/4)*(g/P)^(1/2) ]^g.
Indeed t_g<=fg<=W; binom(W,t)<= (eW/t)^t and the latter expression increases for 0<t<=W (differentiate its logarithm). Also g!>=(g/e)^g and binom(t,2)<=t^2/2. Substitute t<=fg in (3) to get
    Pr(H_g) <= [B*(g/P)^(1-f)]^g.
Zero-size cases already vanish. To sum, h(u)=u log 4 + (u/2) log(P/u) has derivative at least log 4-1/2 for 0<u<=P. Its exponential therefore decreases at least geometrically on integer arguments. Since exp(1/2)/4<1/2,
    Pr(any deficiency) <= 2*4^(-g0)*(g0/P)^(g0/2)               (4)
when g0<=N; otherwise it is zero.

For fixed R and W=2PRk, choose a=ceil(2 log(k/R)) for sufficiently large k/R. Then a<=k/2 and, writing K=k/R,
    f <= (2 log K+1)/K + (4 log K+4)/K^2.
This uses (1-a/k)^k<=exp(-a), and (1-a/k)^(-1)<=2. As k tends to infinity for fixed R, f=O(log k/k), so f<=1/2 and B tends to zero (f log(2e R k/f)=O(log^2 k/k)). Consequently a constant k_R suffices for the conditions in (4) for all k>=k_R, provided W<=P^2. The same argument works with growing R whenever f log(Rk/f) is controlled and B<=1/4, using the exact finite criterion instead of a fixed-R assertion.

For all primes in (P,2P] take R=1, W=2Pk, and the first k hits of each phase in that interval. Every prime <=2P has at least k hits. For sufficiently large fixed k the failure probability is O_k(P^(-(k^2-k+2)/2)), by (1) and (4). More generally at k=ceil(P^eta) with fixed 0<eta<1/2, W<=P^2 eventually, and (4) gives exp(-Omega_eta(k^2 log P)) (or automatic matching if g0>N). At k growing subpolynomially the same estimate holds, with absolute implicit constant for sufficiently large k. These results are independent of the earlier analytic sparse-expansion bound.

## 4. All-prime linear typical width with arbitrary polynomial confidence

Fix A>0. Take a sufficiently large constant k with (k^2-k+2)/2>4(A+2) and satisfying the preceding fixed-R criterion. Assign primes <=floor(n^(1/4)) a separate block of ceil(n^(1/4))^2 slots: each such row has at least ceil(n^(1/4)) candidates, at least the number of those rows, so greedy matching succeeds for every offset. For primes above this cutoff partition by dyadic bands (P,2P] (P an integer power of two, hence P>=floor(n^(1/4))/2 for any nonempty high band). Allocate disjoint blocks of 2Pk slots, with total O_A(n) width. The first k hits of each prime row exist. At uniform global offset modulo the primorial, relative phases within each block are uniform and independent by CRT. No independence across blocks is needed for the union bound. Equation (4) gives O_A(log n * n^(-(k^2-k+2)/8))<=n^(-A) for sufficiently large n. Thus for every A>0 some constant C_A satisfies:
    all primes <=n have distinct multiples in C_A*n slots,
    outside a fraction <=n^(-A) of offsets modulo the primorial.
This improves the width requirement of the prior seed-row entropy tail for polynomial confidence, not the known worst-case exponent. It also applies to a fixed bounded-cofactor family d=ap with 1<=a<=R, p>R prime: allocate small primes and their at most R rows a deterministic O_R(n^(1/2)) block, use W=2PRk for each remaining p band, and condition on nothing about the small cofactor phases. The prime phases alone are independent uniform and all row sites obey their designated prime residue. For fixed R and A select k with g0/2>4(A+2); the same summation gives O_{R,A}(n) width with failure <=n^(-A), for directions <=n in this family. Multiple representations may be assigned to one group; for p>R representations are unique.

## 5. Boundary of the result

The two-hit certificate gives a deterministic necessary condition for any bad phase vector: a small set T witnesses two equal residues for every represented prime, with pair capacity (2). The actual probability estimate relies on independent uniform phases; an adversary can select the phases to agree with some T, so it is not a proof of uniform matching, the unrestricted polynomial-exponent improvement, or the modular child. The finite audit checks the certificate, pair capacity, and probability inequality; the mathematical proof above, not enumeration, establishes the general statement. No historical novelty or official acceptance is claimed.
