# Primitive-prime successor obstruction: an infinite actual-divisor exclusion

Status: **unconditional ordinary mathematical theorem using Bang–Zsigmondy and Dirichlet**, with two exact arithmetic replays of the explicit example and sanity checks. The new elementary Lean transfer is a draft, not compiled. This is isolated support of the existing w13 owner, not a change of claim or a full solution. Parent checkpoint 354d47ab5c9cedc39f3371192bd38dee19f6cc7c.

## 1. Primitive factors of the exponent produce a genuine neighboring-score obstruction

Let tau denote the number of positive divisors. For every odd integer p>1 and odd positive exponent e,
`omega(p^e-1) >= tau(e)` and `omega(p^e+1) >= tau(e)`, where omega counts distinct prime factors. Consequently both divisor counts are at least 2^tau(e). Here is the exact proof.

For each divisor d>1 of e (so d is odd and >=3), apply the classical Bang–Zsigmondy theorem to p^d-1 and to p^(2d)-1. In the first case there is a prime Q_d dividing p^d-1 but no earlier p^i-1 with 1<=i<d. In the second case there is a prime R_d dividing p^(2d)-1 but no earlier p^i-1 with 1<=i<2d. The exceptions are n=2 with p+1 a power of two, and p=2,n=6; neither applies since p is odd, d>=3, and 2d>=6. R_d cannot divide p^d-1, hence divides p^d+1. Since d divides e and e/d is odd, Q_d divides p^e-1 and R_d divides p^e+1. In each of the two families the primes are pairwise distinct: the larger index is primitive and cannot divide the term at a smaller index. Neither family includes 2, which already divides p-1. Adjoin 2 for the divisor d=1. This gives tau(e) distinct prime factors in each integer. Products of arbitrary subsets of distinct primes are distinct divisors; hence the claimed tau bounds.

Reference for the precise theorem and exceptions: https://mathworld.wolfram.com/ZsigmondyTheorem.html ; the theorem is unconditional, not a prime-tuple conjecture. The d=1 case is handled directly rather than invoking the theorem at its exceptional index.

Now suppose r=a*p^e, a>=1, p an odd prime, gcd(a,p)=1, e positive odd. Write T=tau(a)*(e+1)=tau(r), n=r+T-2 and k=T-2. If a<k, the index m=r+a=a*(p^e+1) lies strictly between r and n. Because every divisor of p^e+1 divides m, tau(m)>=2^tau(e). Thus

    2^tau(e) > T-a   ==>   m+tau(m) > r+T=n+2.

This is an actual overtaking successor before n, independent of smooth-divisor lower bounds. If r were a strict record, there must be a next strict record no later than m, so its gap is <=a<k. The analogous predecessor m'=r-a=a*(p^e-1)>0 gives

    2^tau(e) >= T+a  ==>   m'+tau(m') >= r+T,

which precludes strictness of r. These two claims are logically separate; the successor obstruction does not require strictness.

For a=2, T=2(e+1), k=2e. Every odd e>1 with 2^tau(e)>2e is therefore excluded as an attaining index of form 2*p^e at any Good endpoint, and 2^tau(e)>=2e+4 precludes actual strictness. No restriction on n modulo W is needed for the exclusion. This does NOT exclude all records with the same k, only the stated factorization type.

## 2. Infinite, wheel-compatible explicit class missed by the fixed-modulus sieve

Take e0=19^2*23*29*31=7,464,397, e_t=e0*19^t (t>=0), L=34W=12,252,240, m=L/2=6,126,120. Then tau(e_t)=8(t+3). At t=0, 2^24=16,777,216>2e0+4=14,928,798; multiplication of e_t by 19 multiplies the exponential lower bound by 256, so the inequality persists by induction (256*(2e+4)>2*19*e+4). Also phi(m)=1,105,920 and gcd(e_t,m*phi(m))=1.

Fix t. Let b be the inverse of e_t modulo phi(m); the class A=(-e_t)^b mod m is reduced. For any prime p in A, Euler's theorem gives p^e_t=-e_t mod m. Dirichlet's theorem supplies infinitely many such primes, with p odd. Therefore n=2(p^e_t+e_t) is divisible by L, and r=2*p^e_t has exactly tau(r)=2(e_t+1), so f(r)=n+2. It meets the exact wheel and mod-16/mod-17 residue restrictions (n mod L=0), and all fixed-L paired divisor tests, but the true successor r+2 overtakes and r-2 already exceeds the alleged strict record.

Example t=0: inverse b=282373; A=266963; p=6393083 is prime (complete trial division). Its modular power is 4787843=(-e0) mod m. No enormous power is expanded or factored; the exact power notation and primitive-divisor theorem certify the obstruction. The gap k is 14,928,794. The successor shift is k-2=14,928,792. Tau at the successor is >=16,777,216, strictly above its allowed k. This is an exact symbolic family, not a search through endpoints.

## 3. Stronger fixed-modulus limitation for these explicit actual failures

For **any** fixed positive multiple L of W, put m=L/2 and choose distinct odd primes u,v not dividing m*phi(m). Set e=(uv)^t. Then gcd(e,m*phi(m))=1, tau(e)=(t+1)^2, and 2^tau(e)>2e+4 for all sufficiently large t (quadratic exponent versus linear log e). The same Dirichlet construction makes infinitely many n=2(p^e+e) divisible by L and with exact equality at r=2p^e. Nevertheless the true predecessor r-2 and successor r+2 both exceed r+tau(r). Thus these equality families contain no Good endpoints and no actual strict attaining records.

For any shift j with 1<=j<n, gcd(n-j,L)=gcd(j,L) divides j. For j=1..6 verify 2*tau(j)<=j+2, with equality precisely 2,4,6. For odd j>=7, all proper divisors lie at most (j-1)/2; this gives tau(j)<=(j+1)/2, hence 2*tau(j)<j+2. For even j>=8, j/2-1 is not a divisor (it would divide 2), so of j/2 possible proper divisors at least one is missing; tau(j)<=j/2, giving strict inequality. Hence no fixed-L paired test detects these failures at ANY shift, and the test also detects no earlier tie for any j>k>=6. This strengthens the earlier k=6 modulus barrier: here each such L admits infinitely many exact equality candidates with explicit actual divisor obstructions at neighboring indices, not merely a locally compatible equality class.

## 4. Exact tests, Lean scope, and remaining gap

The independent Python and JS replays agree on the example, seven initial exponent-family members, 60 directly factored small power values (both signs, all factors trial-certified), and all 958 shifts that could tie/reject under L=34W. Those tests check constants, signs, margins and the finite modular abstraction. The universal theorem relies on the written proof, not these samples. In particular no claim of primality for a shifted cofactor is based on a probable-prime test.

The Lean draft PowerSuccessor.lean proves the general transfer from a sufficiently large distinct-prime count to an actual successor/predecessor score obstruction, plus the injection-to-prime-count bridge. It intentionally does not assert Bang–Zsigmondy as an axiom or claim it is available in Mathlib. Compile it under the archived pins, and then establish the primitive-prime existence input in Lean (or a direct elementary cyclotomic substitute) before marking the complete result formal. No local Lean binary or Lake was available; network git checkout failed DNS resolution, and the previous support-only commit has no push-triggered workflow. No CI workflow, registry, main STATE or other owner was changed.

Residual: this obstruction is informative for high-multiplicity exponents with divisor-rich e and small a. It is silent for the important linear-cofactor families r=6p, 16p, 50p, 256p, etc. It cannot settle the whole root. The next unclaimed obligation is to use actual prime/cofactor constraints for the small-gap patterns, or prove a bound on predecessor/successor scores that covers arbitrary r, including these linear families. Do not repeat the prior low-range scans or the now-completed power-family proof.
