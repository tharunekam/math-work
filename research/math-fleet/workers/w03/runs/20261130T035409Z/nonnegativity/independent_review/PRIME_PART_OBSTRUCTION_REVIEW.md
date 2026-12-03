# Independent review: the complete prime-part four-cycle group

## Verdict and exact scope

**PASS as an ordinary mathematical proof.** For the sum `Xi_p` of all contributions to `Q_{4,3p+1}` of unordered four-part partitions having a part equal to the prime `p`, the report proves

\[
\lim_{p\to\infty,\ p\text{ prime}}p\Xi_p=-\frac16,
\qquad
\Xi_p<-\frac5{64p}<0\quad(p\text{ prime},\ p\ge2^{48}).
\]

The condition is equality of a part to `p`, not mere divisibility. This is a complete subgroup within the four-cycle sum and an obstruction to a grouping strategy. It is not a counterexample to the full four-cycle sum or to catalog nonnegativity. The small example `Xi_5>0` is consistent with the eventual statement.

This reviewer did not author or edit the report or certificate. The reviewer independently checked the multiplicity decomposition, local kernel estimates, canonical lcm parametrization, harmonic estimates, and quantitative threshold. No large-index computation or compiler run was used. No remote changes were made.

## Reviewed artifacts

| Artifact in `nonnegativity-research/` | SHA256 |
| --- | --- |
| `FOUR_CYCLE_PRIME_PART_OBSTRUCTION.md` | `ee4c0b6343ae800411e45f452bc298d85d29fad382079425ae8147758d6cf0df` |
| `four_cycle_prime_part_certificate.py` | `85125f200c990394caac078c0e92a6fef40733b2a00aa7599667eea9e5c67998` |
| `four_cycle_prime_part_certificate.json` | `d8842d518883300580e4830bfe953b1e850477b9e2842b0147d8bb73eaeb7d33` |

The normalization is the exact finite weighted-divisor normalization from the separately reviewed `LOG_MOMENT_REDUCTION.md`, SHA256 `6fbc2791fe7355a791dbd7a049ad5f3facd587e774e6f16c4ae7950a03b0e17f`.

## Local factors and denominator control

Every tuple in the group has gcd one: its common divisor divides a part equal to the prime `p`, whereas the total `3p+1` is not divisible by `p`. Thus all local minimum valuations vanish, and the exact factor at a prime `ell` is

\[
j_{\ell,\nu}=\frac{\ell+(-1)^\nu(\ell-1)^\nu}{\ell+1}.
\]

For the kernel of `(1,a,b,c)`, the count `nu` ranges from zero to three. A count of one has absolute factor at most one. For a count at least two, the numerator bound gives `|j| <= ell^(nu-1)`. The exponent of `ell` in `abc/lcm(a,b,c)` is at least `nu-1`, so multiplying the local inequalities proves `|K_3(a,b,c)|/(abc) <= 1/lcm(a,b,c)`. No positivity assumption on the triple kernel is made.

For `(1,1,a,b)`, every factor is positive; a prime dividing both entries has factor `(ell^2-ell+1)/(ell+1) <= ell`. Consequently `0<K_2(a,b)<=rad(gcd(a,b))<=gcd(a,b)`. Both kernel estimates remain valid with entries equal to one or with repeated entries.

## Canonical lcm parametrization

For a positive ordered triple of sum `N`, put `g=gcd(a,b,c)` and normalize to `a',b',c'` with common gcd one. Let `u=gcd(a',b')`, `v=gcd(a',c')`, and `w=gcd(b',c')`. These three pairwise gcds are pairwise coprime, so there are positive integers `A,B,C` with

\[
a=guvA,\quad b=guwB,\quad c=gvwC.
\]

The construction is canonical and injective because the seven parameters reconstruct the ordered triple. Primewise, after normalization at least one valuation is zero. If two are positive, the corresponding pairwise gcd supplies the lesser valuation and the residual entry supplies the difference. This proves the exact identity

\[
\operatorname{lcm}(a,b,c)=guvwABC.
\]

All six remaining parameters are at most `N`, and `g` divides `N`. Dropping the additive and coprimality constraints in a positive sum therefore bounds the reciprocal-lcm sum by `(sum_{g|N}1/g) H_N^6 <= H_N^7`. For `N<3` the original triple sum is empty, so the estimate still holds.

## Multiplicities and the analytic estimate

There are exactly three disjoint classes, with one, two, or three copies of `p`.

With three copies the only tuple is `(1,p,p,p)`, giving

\[
T_p=-\frac{(p-1)^3-p}{6p^3(p+1)}.
\]

With one copy the remaining positive entries sum to `2p+1`, exclude `p`, and are at most `2p-1`. None is divisible by `p`. The local factor at `p` is `1/(p+1)` and the other factors are those of `K_3`. The ordered-triple factor is exactly `1/(6p)`, including repetitions among the three variable parts. Hence

\[
|U_p|\le\frac{H_{2p+1}^7}{6p(p+1)}.
\]

With two copies the remaining entries sum to `p+1` and exclude `p`. The factor from the two identical retained parts and ordered pair is exactly `1/(4p^2)`, including the case `a=b`. The local factor at `p` is positive and at most `p`, and the other factors are bounded by `gcd(a,b)`. Symmetry gives

\[
\sum_{a=1}^{N-1}\frac{\gcd(a,N)}{a(N-a)}
=\frac2N\sum_{a=1}^{N-1}\frac{\gcd(a,N)}a
\le\frac{2\tau(N)H_N}{N}.
\]

The final inequality follows by summing `gcd(a,N) <= sum_{d|gcd(a,N)} d`; the upper endpoint becomes `H_{N/d-1}`, with `H_0=0`. The divisor bound `tau(N)<=2sqrt(N)` yields

\[
0<V_p\le\frac{H_{p+1}}{p\sqrt{p+1}}.
\]

The excluded pairs are reintroduced only in the positive upper bound, so the three classes are not double counted. Therefore `|Xi_p-T_p|` is bounded by the stated sum `E_p`, and `pE_p` tends to zero by the logarithmic harmonic bound. This proves the normalized limit independently of the finite certificate.

## Explicit threshold and resolution of the review question

The report correctly applies the decreasing functions `(3+log x)^7/x` and `(2+log x)/sqrt x` above `x=2^48`. The crude bounds `log 2<1` and `log 2>=1/2` suffice to verify both the derivative signs and the integer comparisons `51^7/2^48<1/64`, `300/2^24<1/64`.

**The two small errors are bounded after multiplication by `6p`.** Equation (16) gives `6pE_p<1/32`, so `E_p<1/(192p)`. For `p>=7`, the exact numerator identity `p^2(p-7)+4p-2>=0` gives `|T_p|>=1/(12p)`. Thus

\[
\Xi_p<-\frac1{12p}+\frac1{192p}=-\frac5{64p}.
\]

An initial reviewer question arose from an abbreviated message that did not state the `6p` scale. Reading the frozen report resolved it: the source already contained the correct scaling and arithmetic. No correction or hash change was required.

## Certificate and remaining obligation

The certificate code and output were inspected. Its ten group partitions at `p=5`, 1,920 divisor products, and 45 canonical triple parameter checks are small interface checks, not evidence extrapolated to large primes. The reported exact decomposition is `U_5=127/26880`, `V_5=7/450`, `T_5=-59/4500`, giving `Xi_5=14453/2016000>0`.

For full `Q_{4,3p+1}>=0`, the complementary class with no part equal to `p` must contribute at least `-Xi_p`, and therefore more than `5/(64p)` in the stated range. The required contribution is asymptotic to `1/(6p)` along primes. Its existence or impossibility is not established here. No full coefficient sign or kernel claim is made.
