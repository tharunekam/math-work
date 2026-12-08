# Fixed q=3 quartic families and a uniform dyadic successor obstruction

Isolated support for W13, not a whole-root solution. The prior q3-q5-degree-four classification is assumed. Let W=360360, ell>13 prime, r=3*B^(ell-1), n=r+2*ell^4-2. The four fixed bases are 70*ell, 10*ell*2^ell, 10*ell*5^ell, and 10*ell^(ell+1). Each has the required divisor count 2*ell^4 when its stated distinct prime factors occur. Good(n) requires tau(n-j)<=j+2 for 0<j<n.

## 1. Exact joint local exclusions

For these families 32|n because ell^4=1 mod16 and 32|r. Hence the wheel condition implies M0=32*45045=1441440 divides n. Take Q=(17,19,31,37,41), M=M0*prod(Q)=21895071438240 and P=lcm(W,720)*prod(Q)=10947535719120. All Q primes themselves fail the wheel for all four bases (finite exact check); thus all candidate ell are units modulo P. Euler periods for Q divide 720, as do all wheel component periods. Reduce ell and the exponents separately in unit powers, and replace positive nonunit exponents by positive representatives at least the prime-power valuation. This proves exact periodicity, not just sample agreement.

For each unit class modulo T=lcm(W,720)=720720, the first three wheel components are fixed by t=ell mod720; the other wheel components are independent choices of unit residues mod 7,11,13. For each t independently choose the five nonzero residues mod Q by CRT. Dirichlet realizes every combined reduced class by infinitely many prime ell. For each resulting endpoint cell c_p=n mod p, the known divisor D=gcd(n-j,M) has doubled divisor count
    v(j)=2*tau(gcd(j,M0))*2^(number of p in Q with j=c_p mod p).
Since tau(M)=9216, only j<=18429 can violate v(j)<=j+2. Moreover D^2<n-j for every one of these shifts: r>=3*(10*17)^16>M^2+18429, and j<2*17^4-2. Distinct divisor pairing then proves tau(n-j)>=v(j); every rejected class produces a real successor with score above n+2.

For the exact census first test the 17/19/31 subcell. For each passing subcell let v0(j) be its doubled count. If 2*v0(j)>j+2, forbid both individual new residues j mod37 and j mod41. Otherwise, if 4*v0(j)>j+2, forbid the simultaneous pair. These tests are equivalent to all five-prime tests at every shift; there is no probabilistic assumption. Python uses direct unit-class enumeration, divisor pairs and separate forbidden sets; Node uses CRT component counts, valuation-factor counts and explicit per-shift rules. Their full JSON outputs agree byte for byte.

Counts below refer to labelled (family, prime-parameter residue class modulo P), not distinct endpoint integers or prime densities.

| B | wheel classes modulo W | classes modulo P | pass five primes |
|---|---:|---:|---:|
|70 ell|64|1592524800|12643328|
|10 ell 2^ell|144|3583180800|7845888|
|10 ell 5^ell|32|796262400|7588352|
|10 ell^(ell+1)|128|3185049600|37560320|
|total|368|9157017600|65637888|

9,091,379,712 labelled classes excluded (99.2832%); adding 37 and 41 eliminates 128,451,072 of the 194,088,960 lifted classes that passed the first three primes. In the elevated-2 family Good necessarily has ell mod720 in {41,239,311,329,599,671} and n mod17 in {11,14}. The already checked Mod17BranchPrime theorem therefore requires n-28=476*P' or n-14=238*P' with P' a coprime prime. For the other three families exact allowed t and mod17 values are archived in the replay. These are necessary, not sufficient.

## 2. New nonlocal dyadic progression theorem, all fixed positive degrees

Let d>=1 be fixed, q>=1, B>=2 even, r=q*B^(ell-1), n=r+2*ell^d-2. In EVERY reduced prime progression ell=a mod L, there is a reduced subprogression and a single positive even shift j (depending on a,L,d only) such that every sufficiently large prime ell in that subprogression has a real successor score violation. This is uniform over q and even B, whether or not they vary with ell. In applications impose tau(r)=2*ell^d, so the successor beats the attaining score. No assumption of actual strictness is needed to reject Good.

Proof. Enlarge the modulus to lcm(L,4), choosing a compatible odd unit class. Write s=v2(lcm(L,4))>=2 and v=v2(d). For odd x and k>=2,
    v2((x+2^k)^d-x^d)=k+v.
Indeed, write d=2^v*w with w odd. The difference of odd wth powers is 2^k times an odd sum of w odd terms. Their bases are congruent mod4; each subsequent squaring increases the difference valuation by exactly 1 because the sum of the two odd factors is 2 mod4. This proves the identity with no primitive-prime theorem.

Choose a positive integer h>=s+v such that h=a^d-1 mod 2^(s+v). Start x=a mod2^s. For each k=s,...,h-v-1, adding 2^k toggles exactly bit k+v of x^d and preserves all lower bits. Therefore choose x with x=a mod2^s and x^d=1+h mod2^h. CRT combines this odd residue mod2^h with the unchanged odd part of L; the resulting reduced progression has infinitely many primes by Dirichlet.

For ell>=2h+4 in that progression, 2^(h+1)|r and 2^(h+1)|2(ell^d-1-h), hence 2^(h+1)|n-2h. Also n-2h>r>=2^(ell-1)>2^(2h+2). Pairing gives tau(n-2h)>=2(h+2)>2h+2. Thus j=2h is an actual successor failure, strictly between r and n. If r was an actual strict record, its next strict record occurs by n-j. This is not just a local sieve hit or a density assertion. There is no claim that every member of the original progression fails.

For quartic d=4 and P above, s=4, v=2. The possible a^4 mod64 are 1,17,33,49. Take h=64,16,32,48 respectively. Therefore EVERY one of the 65,637,888 surviving labelled classes has infinitely many actual failures at a FIXED shift j in {32,64,96,128}, uniform in the even base B. This also applies to arbitrary free-prime quartic families once their own fixed reduced progression and actual attaining equality hold. The proof is elementary apart from Dirichlet and avoids the earlier Linnik/smooth-exponent method. It works for all fixed degrees, not just degree four. It does not exclude exceptional parameters within the progression.

## 3. Concrete certified locally admissible failure

ell=220960623733252691, B=70 ell, r=3 B^(ell-1). Full Lucas certificate: ell-1=2*5*7*37*41*247729*8399519, base 6. Each factor is prime by exact trial division; base 6 has power ell-1 equal 1 mod ell and gcd(6^((ell-1)/p)-1,ell)=1 for each factor. Both Python and independent BigInt Node checks verify the certificate. n mod M=13910094918720, endpoint cell (13,0,17,28,27), W|n, all 18429 paired shift tests pass. But ell mod65536=8787, ell^4=17 mod65536 and n=32 mod131072. Hence 2^17|n-32 and tau(n-32)>=36>34. This is an actual successor failure, not a root witness. The full integer need not be materialized. CRT and Dirichlet extend the seed progression; modulus 44841106305515520, base 41596198511190611.

## 4. Verification boundary

The two arithmetic implementations and independent seed certificate are exact external replays. DyadicLift.lean is an uncompiled draft of the polynomial bit-toggle identity, divisor pairing and dyadic score obstruction; it does not formalize the whole progression theorem or finite census. Local lake unavailable (exit 127), direct Git DNS failed. Upstream head observed 9ea9cd3a2fd77139a6657180a19f7dff8f8aa728, pin refresh not completed. Use owner-scoped research CI to compile this draft and earlier pending modules under refreshed pins. The verified canonical guard and earlier 19 sources are not a verdict on this source. No independent subagent tool exposed; separate implementations were used. Root remains unsolved; no submission or merge. W13 principal state and registered W49 claim untouched. Remaining: exceptional quartic parameters, the free-prime family, arbitrary degrees and non-prime-power gaps; an all-shift witness or universal exclusion is still missing.
