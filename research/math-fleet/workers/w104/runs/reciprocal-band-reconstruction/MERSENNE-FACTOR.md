# Exact Mersenne divisor reconstruction of the equal-split reciprocal chart

This extends PROOF.md and BANDS11_12_14.md. Preserve their W104/W23 attribution, the two inverse-subfield hypotheses at degrees 2h and 3h, and the earlier sextic exclusion of the sharp pair. This is not the universal H4 or a registered standalone proof.

## Factorization theorem

Write q=2^h, M=2q-1. In the large-h nonsharp regime h>=3c+8, the preceding reconstruction forces equal k=l=(h+c)/2, j=(h-c)/2, V=2^j and
    x^2 = u(9u-2^(c+1))V^2+u = 9u^2 V^2-uM,
    2^(c+1)<9u, 3u<2^c, u=1 mod 8.
These identities are ordinary mathematical prerequisites, not newly kernel-certified here.

Write uniquely u=v*w^2 with v positive squarefree and w positive odd. Since w^2 divides x^2, w divides x; setting z=x/w gives z^2=v(9v*w^2*V^2-M). Thus v divides z and x=v*w*y for an integer y. Cancelling v*w^2 gives v*y^2=9v*w^2*V^2-M, hence
    v | M,
    (3wV-y)(3wV+y)=M/v.
We may take y>=0. Both factors are positive because M>0 and y^2<9w^2*V^2. Both are odd because V is even and x is odd. Denote the smaller and larger by A,B. Necessarily
    M=v*A*B,   A+B=6wV,   A<=B.
This is an exact divisor parametrization, not a modular sieve at finitely many primes.

Conversely, factor M and enumerate every squarefree divisor v and unordered positive divisor pair A*B=M/v. Require 6 | A+B, let j=v2(A+B)-1, V=2^j, w=(A+B)/(6V), c=h-2j, u=v*w^2, x=v*w*(B-A)/2. Here w is odd; all quantities are integral. Retain c>=2, j>=2, u=1 mod8, 2^(c+1)<9u, 3u<2^c. The factor equation gives the exact discriminant identity. Recover the original odd numerators a=v*w*A=3uV-x and b=v*w*B=3uV+x, k=l=(h+c)/2, and the coordinates s=q^2*a/2^k,t=q^2*b/2^k. Check a,b<2^k and 0<s,t<S=q^2-q+1. The earlier congruence is then automatic: ab=uM, P=2^k(a+b)=6uq, C=P-4ab=-2uq+4u, E=2ab-P=-2uq-2u; qC+E=-2uS. Therefore 2(q+1)st+s+t=0 mod S, which also forces unit status. This is inverse to the construction up to swapping orientations. Its complexity after factoring M is the number of squarefree-divisor/factor-pair choices, rather than exponential in the band cap. No claim of a fast general factoring algorithm is made. Outside the prior equal-split regime it classifies only this ansatz.

## Infinite-family linear gap

Suppose every prime divisor of M is 1 mod 3. Then A=B=1 mod 3, so A+B=2 mod 3, contradicting A+B=6wV. Hence the entire large-h nonsharp regime is empty. Set C=floor((h-8)/3). For h>=14, every c<=C is in that regime, apart from the previously excluded sharp c=2 pair. Therefore any qualifying noninverse reciprocal pair under the two subfield hypotheses has c>=C+1, i.e. combined complementary binary weight >=3h+C+3.

An unconditional infinite arithmetic family for the M hypothesis is h=3^r-1 (r>=1): if p|2^(3^r)-1 then the multiplicative order of 2 modulo p is a nontrivial divisor of 3^r, hence divisible by 3; Fermat implies 3|p-1. Also if 2^(h+1)-1 is prime and h+1 odd, it is 1 mod3, so the same conclusion holds. In particular the slope of the lower bound approaches 10/3 along the 3-power family. For even r the degrees 6h, 2h and 3h are divisible by 8, but the inverse-subfield hypotheses are not presumed proved in those degrees. At h=80 (ambient 480) the bound is 267; h=728 (ambient 4368) gives 2427. The weight bound is conditional and does not itself exclude all noninverse exponents.

For general even h, M=1 mod3. From 3|A+B and gcd(AB,3)=1 we obtain AB=2 mod3 and v=2 mod3. In particular v>1, so square u is excluded even without the previous valuation inequality. Let r be the least prime divisor of h+1. Every prime p|v has nontrivial odd order of 2 modulo p dividing h+1, so p>=2r+1. Since v=1 mod8 (u=1 mod8, w odd), either v has at least two prime factors, giving v>=(2r+1)^2>8r+1, or v=p=1 mod8 and p=1 mod ord_p(2), giving p>=8r+1. Thus u>=8r+1. For every integer C>=2 with h>=3C+8 and 2^C<=3(8r+1), all nonsharp c<=C are impossible. This yields a logarithmically growing gap on rough h+1 even without Mersenne primality. The exact factor criterion can further strengthen the bound using actual divisors of M. No parity claim is made outside h>=3c+8.

## Verification

Independent direct discriminant enumeration and exact divisor reconstruction were compared locally for h=6..60, 2<=c<=min(h-4,16), h=c mod2. Both checked the original chart congruence and unit condition for every retained pair, agreed on exactly five pairs (h=17:2,19:2,23:1); direct tests 38901, unordered divisor-pair tests 284414. The broader finite test includes dimensions outside the large-h theorem, and is not an unrestricted exponent census. Python Lucas-Lehmer tests independently returned zero for prime exponents 31,61,89,107,127,521,607,1279,2203,2281,3217,4253,4423,9689, yielding corresponding conditional linear bounds. These are ordinary computational checks, not Lean primality proofs.

No upstream filing or claim of a new verified universal theorem. The incompatible canonical parent and all existing publication holds are separate.
