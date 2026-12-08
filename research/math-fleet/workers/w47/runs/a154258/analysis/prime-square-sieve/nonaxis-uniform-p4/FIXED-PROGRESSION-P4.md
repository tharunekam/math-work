# Exceptional squareclass deletion and nonaxis P4 in every fixed prime progression

Written analytic extension of NONAXIS-P4.md (ecde4090f0986ff66e94dcabc899a11cca0064ed). It removes both special character-control primes and permits an arbitrary fixed congruence condition on the root, preserving the four-factor bound and roughness exponent. No Lean acceptance, no P3, no genuine prime assertion.

## Statement

Fix an integer q>=1 and any unit residue b modulo q. There exist epsilon>0 and c_q>0 such that for every sufficiently large X and every eligible supplied offset u=F_i+F_j^2<=X^epsilon, at least c_q of the proportion of primes m in (X,2X] with m=b mod q admit an eligible competing shift v=F_s+F_t^2 such that:
  * (m-1)^2 < r=m^2+u-v < m^2;
  * r is odd, squarefree, Omega(r)<=4, and P^-(r)>X^(103/1000);
  * d=v-u is globally nonaxis, both competing indices exceed both supplied indices by a constant times log X, and the prime factors are private to d in the full bounded dyadic dictionary.

The constants are uniform in u (including either parity and fixed u). On a positive fraction of roots in this progression, any predetermined nonempty family U_X of eligible offsets <=X^epsilon has a positive fraction with witnesses, of which at least c_q|U_X|/28 are distinct pairwise coprime residuals. All the index-matching and deterministic candidate deletion corollaries of NONAXIS-P4.md hold relative to this progression.

## 1. Delete the exceptional character geometrically

Use L=ceil(epsilon log_phi X)+3 and the same deep rectangle 2L<=s<=3L, 3L+3<=t<=4L. In fact the correction c0=F_s-u satisfies the stronger inequalities
    0<c0<F_(3L)<F_t
because u>=2 and t>=3L+3. Hence d=F_t^2+c0 lies in (F_t^2,F_t^2+F_t), and in particular is never a square. It remains globally nonaxis by the earlier exact interval proof.

For ANY fixed positive squarefree D>=2, at most one ordinary index s for a fixed t can yield a displacement with squarefree part D. Indeed such displacements have the form D k^2. If D k^2>F_t^2, then D(k+1)^2-D k^2=2Dk+D>2 sqrt(D) F_t>F_t. Two such integers cannot be in our interval of length F_t. The shift is injective in s, so there is at most one candidate per t. This bound is uniform in D, including D varying with X. It also holds if we simply consider any integer D>=1 (for D=1 the interval has no squares).

Let P be the least common multiple of 240 and the Fibonacci periods modulo every prime dividing q. It is a fixed positive integer. Restrict s=i and t=j modulo P. This retains a fixed positive multiple of (log X)^2 distinct pairs and protects 2,3,5,7 and every prime divisor of q: each such prime divides d, so it cannot divide r at unit root primes. The parity and original eligibility are preserved.

For the Gallagher character theorem at Q=X^(10epsilon), a nonprincipal quadratic primitive character associated with positive d is determined by its positive squarefree part D (its positive fundamental discriminant is D or 4D). The single possible exceptional primitive character, if it is a character of that type at all, corresponds to exactly one positive squarefree D. Delete the at most O(log X) pairs in its squareclass; the remaining number is still asymptotic to the cylinder size. No need to identify the exceptional character effectively. There is no nonsquare or nonexceptional sign-cylinder assumption left; in particular it is harmless if q is divisible by 13, 37, or both. The same deletion is valid after any additional predetermined o((log X)^2) candidate exclusions.

For all remaining d, the previously established Gallagher large-prime measure transfer applies with arbitrarily small fixed error by choosing epsilon sufficiently small, exactly as in NONAXIS-P4.md. This is independent of the value of D. The conductor is <=4d<X^(10epsilon) for large X. The weighted sieve parameters and exact numerical threshold <4 remain unchanged.

## 2. Prime-argument sieve in a fixed residue class

Denote M_q=pi(2X;q,b)-pi(X;q,b) ~ X/(phi(q)log X). At p not dividing q, the local bad unit density g(p)=nu(p)/(p-1) is unchanged (nu is the number of nonzero roots of x^2=d mod p). At p dividing q no bad event occurs and g(p)=0. In applying the prime-argument linear sieve and the small-prime vector sieve, omit the primes dividing q. For a squarefree support modulus k coprime to q, each CRT class for the polynomial condition and m=b mod q is one reduced class modulo qk. The main term is M_q times the same product of local densities. The total modulus budget, including the fixed q, remains within the Bombieri-Vinogradov range because the original exponent was A+rho=.4999<.5. Weighted BV with fixed divisor weights therefore gives an error o(M_q V1(z)) uniformly in all d; the finitely many primes dividing q do not change the dimension-two product upper bound. The large-prime linear measure transfer and its small-prime fundamental lemma apply exactly as before, since the omitted primes are fixed and eventually all in the small-prime part. The same lower and upper prime-argument main-term inequalities hold with M_q.

For the higher-prime subtraction, the integer Selberg sieve is now restricted to integers m=b mod q. For p not dividing q and p>z the CRT conditions leave nu(p) classes modulo qp, with main sequence size X nu(p)/(qp). At primes l not dividing q the density h(l)=(1+nu(l))/l is unchanged. At l dividing q the joint integer sieve has no bad event: m and m^2-d are units. Hence h(l)=0 there. Let V2(z) be the integer joint survival product, V1(z) the prime-root survival product, both with p dividing q omitted. The crucial normalization remains
    V2(z)/V1(z) = product_{l<=z, l does not divide q}(1-1/l),
    (X/q) V2(z)/(M_q V1(z)) -> exp(-gamma)/a,
where a=.103 and z=X^a. Indeed the missing fixed Euler factors multiply the Mertens product by q/phi(q), exactly cancelling the factor phi(q)/q from (X/q)/M_q. All Selberg endpoint errors are bounded as before: fixed q in the CRT step does not increase the O(local class count) endpoint error, and the level L_sieve=X^B/p and absolute error summation are unaltered. The same Dickman denominator transfer applies after omitting finitely many fixed primes. The high-prime coefficient exp(-gamma)/(a sigma_2((B-s)/a)) therefore remains exactly the previous one. No extra loss from the progression is charged in the explicit Richert threshold.

For each eligible d the positive weighted main term is at least c3 M_q V1(z), with c3>0. The prior large-square removal estimate is o(X/log^A X) for any fixed A at this fixed cutoff (as used in FOUR-FACTOR.md), hence remains negligible after restriction to one fixed q. This gives the same squarefree P4 count per d.

## 3. Uniform second moment and arbitrary original families

The independent-unit second-moment model omits the primes dividing q, where every candidate survives. Its collision proof is unchanged for the deep rectangle, since the estimates are on a single ordinary-coordinate interval of length Theta(log X) and distinct unequal shifts, not on the positions of the intervals. The fixed period cylinder has positive relative density depending on q; removal of O(log X) pairs changes its normalization by 1+o(1). In the actual prime-root model with m=b mod q, use the same dimension-four upper sieve at the small fixed-power cutoff and CRT/BV for qk (k coprime to q), as in Section 2. The normalization is relative to M_q. It gives a bounded normalized second moment with constant allowed to depend on q, while the first moment has a positive lower bound. Cauchy-Schwarz gives the stated uniform per-offset positive probability.

The exceptional set for shared factors is o(X/log X), hence also o(M_q) for fixed q. Thus all privacy conclusions and the averaging and greedy matching in NONAXIS-P4.md carry over to the root progression. This proves the claim, retaining the analytic dependencies of the prior P4 paper rather than asserting an independent distribution theorem.

## 4. Simultaneous finite compositeness constraints

As a corollary, let D0 be ANY fixed finite set of signed integer displacements. There is a fixed reduced root progression such that for all sufficiently large primes m in it every m^2-d0, d0 in D0, is composite, yet on a positive fraction of those roots every given sufficiently small original offset (in the uniform per-offset sense above) admits a genuinely nonaxis squarefree P4 competitor. For each nonzero d0 choose a distinct odd prime p not dividing d0 at which d0 has a nonzero square root. Existence follows from the elementary infinitude of prime divisors of the nonconstant polynomial x^2-d0: if all prime divisors belonged to a finite set, take x0 with f(x0)!=0, multiply x0's polynomial increment by the product of the listed primes times f(x0), and the quotient f(x)/f(x0) is 1 modulo every listed prime, yet unbounded. Primes dividing d0 and the previously used primes can therefore be avoided. Choose a root modulo each p and use CRT to form a reduced progression. For d0=0 the residual is already m^2. For large m each named divisor is proper. On this same progression apply the theorem: the new competing d is divisible by every p dividing q, so is not any of the prescribed nonzero displacements (which are units at their assigned p). The conclusion is on a fixed positive fraction of this fixed progression, not a uniform claim for growing moduli or all axis displacements.

The independent finite geometry check in the neighboring source confirms the one-per-squareclass mechanism using squarefree-part extraction on explicitly computed near-square intervals. The mathematical reason is the exact spacing bound above. This result cannot establish an actual prime or P3 and cannot be submitted as the registered H2 theorem.
