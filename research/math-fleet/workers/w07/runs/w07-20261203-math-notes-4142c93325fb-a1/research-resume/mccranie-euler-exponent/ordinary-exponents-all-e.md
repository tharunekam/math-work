# The two ordinary exponents are at most sixteen

This note extends the exponent bounds to the case where the Euler exponent is one. It concerns hypothetical solutions of the original equation, and does not exclude their existence.

**Theorem.** Let odd `k >= 3` and three distinct primes satisfy

`k sigma(n) = (k+1)n + k-1`, `n = p^a r^b q^e`,

where `a,b` are positive even integers and `q = e = 1 (mod 4)`.
Then `a,b <= 16`, including when `e=1`.

For `e>=5`, the proof is the ordinary-exponent argument in
[exclude-thirteen.md](exclude-thirteen.md). Here is the additional argument
needed for `e=1`, with enough detail to check the extension independently.

Distinguish either ordinary prime `x`, of even exponent `c`, and write the
other cofactor as `M`, its divisor sum as `S`, and `N=k+1`. Isolating the
distinguished prime gives positive integers

`D = NM-kS`, `g = NM-xD`,

and the exact identity

`x^c g = kS+(k-1)(x-1)`.

Here `S>2k`, since the cofactor contains two distinct primes greater than
`k`. If `x>=S`, the identity and `c>=2` would give
`x^2 <= x^c < k(S+x) <= 2kx`, and thus `x<2k<S`, a contradiction.
Consequently `x<S`. The saturated abundancy differs from `N/k` by

`0 < delta = g/[k(x-1)M] < (8/3)/[x^c(x-1)]`.

The last inequality uses `S/M<N/k<=4/3`. In the profile argument, the
remaining Euler factor is either omitted, saturated, or exact. Its exact
numerator has 2-adic valuation one. The saturated distinguished ordinary
factor contributes at least one factor of two to the denominator. All
other representative factors have nonpositive 2-adic valuation. Thus
every profile value `L` has `v_2(L)<=0<v_2(N/k)` and remains separated by

`|L-N/k| >= 1/[k(x-1)B]`.

The transition alternative in [profile-bound.md](profile-bound.md)
therefore remains valid with `Lambda=3k(x-1)`. Use `K=28` for `x>=13`,
`K=32` for `x=11`, and `K=96` for `x=5,7`. The corresponding local error
coefficients are at most `65/48`, `11/8`, and `35/24`. The sums of two
normalized local errors and the saturated excess are respectively
strictly less than one; for the latter two constants the non-strict
coefficient sums equal one and the actual error inequalities are strict.

It remains to check that allowing an exponent-one slot does not invalidate
the denominator bound `B<=Lambda^6`. All intermediate profiles and all
orders except the last order in the earlier proof already have
`B<=Lambda^5`, independent of the exponents. In that last order put

`U=s-1<=Lambda`, `V=t-1<=Lambda U`,
`s^u<=Lambda V`, `t^v<=Lambda s^u`.

Exactly one of `u,v` is one, and the other is positive even.

* If `u=1`, then `s^u t^v<=Lambda s^2<=Lambda(Lambda+1)^2<=Lambda^4`.
* If `v=1` and `u=2`, then `t<=Lambda s`, so
  `s^u t<=Lambda s^3<=Lambda(Lambda+1)^3<=Lambda^5`.
* If `v=1` and `u>=4`, then `s^(u-1)<Lambda^2` and `t<=Lambda s`.
  Hence `s^u t < Lambda^[1+2(u+1)/(u-1)] <= Lambda^(13/3)`.

All estimates use `Lambda>=36`. Thus every stopping profile satisfies
`x^c<=Kk Lambda^6`. The explicit comparisons are

`28*3^6=20412<13^4`,
`96*3*36^6=626913312768<5^17`,
`96*5*90^6=255091680000000<7^18`,
`32*9*270^6=111577100832000000<11^17`.

For `x>=13`, this gives `x^c<20412 x^13<x^17`. For `x=5,11` it also
gives `c<17`, and for `x=7` it gives `c<18`. Since `c` is even, `c<=16`
in every case.

This is a written proof using the independently reviewed profile lemma.
It is not a Lean proof, a canonical submission, or a solution of the
whole McCranie conjecture. Priority is undetermined.
