# Extended Chernick Carmichael numbers are never one more than a fourth power

For r ≥ 4 let m be a positive multiple of 2^(r−4). For r=3 allow every positive m. Form

    N_r(m) = (6m+1)(12m+1) ∏_{j=0}^{r−3} (18·2^j m+1).

**Theorem.** If all r displayed factors are prime, then N_r(m) ≠ k⁴+1 for every natural k. For r=3 the conclusion holds for every positive m without the prime-factor hypothesis. The theorem excludes this entire standard construction as a source of witnesses for MSE 3336724. Other Carmichael constructions and other base-3 pseudoprimes remain possible.

## Reduction to sixteen positive parameter classes

For r≥4 put m=2^(r−4)t, and for r=3 put m=t. Write N−1=tJ(t). Its linear coefficient is 18·2^(r−2) times the scale m/t. In particular J(0) has no prime divisors outside 2 and 3. For any prime p>3 dividing t, the factor J(t) is congruent to J(0) modulo p. Thus if N−1=k⁴ then the p-adic valuation of t is a multiple of four. Taking the remainders of the 2- and 3-adic valuations modulo four gives

    t = s x⁴,     s=2^a 3^b,     0≤a,b<4.

Since x⁴ divides k⁴, x divides k. On putting u=x⁴, the integer (k/x)⁴ equals sJ(su).

## All r ≥ 14

Every odd prime divisor p of k⁴+1 is 1 modulo 8. In fact k has multiplicative order eight modulo p: k⁴=−1 and k⁸=1. Consequently neither 5 nor 13 divides N.

At either prime, the multiplier 18·2^(r−4)s is a unit and 2 is a primitive root. The r−2 consecutive indices j include a complete period for both 5 and 13. If x were a unit modulo either p, one of the factors 18·2^j m+1 would vanish there. Hence 65 divides x. Reducing the fourth power (k/x)⁴=sJ(sx⁴) at these two primes now shows that sJ(0)=2^(2r−5+a)·3^(2+b) is a nonzero fourth power at each.

At 5 write 3=2³. At 13 write 3=2⁴. The discrete exponent of a fourth power is divisible by four in both cyclic groups. Modulo four these two requirements are

    2r+1+a−b ≡ 0,       2r−5+a ≡ 0.

They give b=2, and a=1 if r is even, a=3 if r is odd. Up to this point we have used no factor primality hypothesis.

Choose j in {0,1,2,3} congruent to r modulo four. The factor at this index has the form

    18·2^j m + 1 = 1 + 2^(r−3+j+a)·3⁴·x⁴ = 1 + 4z⁴,
    z = 3·2^((r−5+j+a)/4) x.

The exponent is a nonnegative integer. Sophie Germain's identity splits this designated factor into (2z²−2z+1)(2z²+2z+1). Both integers exceed one because z≥3. This contradicts its primality.

## Ranks 4 through 13

The same sixteen-class reduction leaves only s=18 at the even ranks and only s=72 at the odd ranks. The finite step is exact. Let c⁴ be the fourth-power content extracted at 2 and 3 from sJ(su). If sJ(sx⁴) equals a fourth power then A(x⁴)=sJ(sx⁴)/c⁴ equals another integer fourth power. The certificate checks all residues of x modulo one of 256, 5, 13 and 17 for each excluded class. At p=5 and 13 a vanishing original factor is impossible because p cannot divide k⁴+1. At p=17 a vanishing designated factor contradicts its primality: every displayed factor is 1 modulo 3, while 17 is 2 modulo 3. This also settles the possible equality with 17.

For every remaining class the preceding Sophie Germain index is in range. At r=4 it is 0, at r=5 it is 1, and for r≥6 there are at least four indices. The prime-factor contradiction follows for all ten ranks.

## Rank 3

Modulo 256, fourteen parameter classes fail the normalized fourth-power test. At s=1 the normalized value is 1296u²+396u+36. It lies strictly between (36u+5)² and (36u+6)² for u≥1. In the remaining class s=36 the value is 46656u²+396u+1, strictly between (216u)² and (216u+1)². Neither can be a square.

## Reproduction and scope

Run `node verify.cjs` and `node independent.cjs` in this directory. The first program reconstructs the coefficients and modular tables. The second enumerates subsets to obtain the coefficients independently, then evaluates the original product directly on every residue of each actual obstructing modulus. It checks 39,526 residues and 1,408 normalized coefficients for the 164 eliminated classes in ranks 3 through 13. The argument for r≥14 applies to arbitrarily many factors without extrapolating a finite search.

The family and its eligibility condition are documented in [OEIS A318646](https://oeis.org/A318646) and [Dubner's account](https://www.maths.tcd.ie/EMIS/journals/JIS/VOL5/Dubner/dubner6.html). Independent of the prime-factor hypothesis, the adjacent certificates also exclude selected individual ranks in full.
