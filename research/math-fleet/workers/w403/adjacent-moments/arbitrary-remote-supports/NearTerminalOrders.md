# Six moving velocities at terminal gaps two and three

Let `k,j` count ordinary and exceptional moving marks in a positive affine identity of the W403 factorial moments. The smaller of their terminal orders `k+1,j+3` is `K=2^A≥16` and the larger is `Q=K+g`. Write `u` for the least positive velocity.

**Theorem.** If `g=2` or `g=3`, there must be **six distinct positive velocities at most `76u`**, for arbitrary positive fixed bases and unbounded moving counts and offsets. If `g=1`, the top coefficient already excludes the identity. Together these conclusions remove all exact five-velocity identities at the three nearest distinct terminal orders.

At gaps four, six and eight, there is no positive ray at any number of velocities. For these even gaps, as `K≥16>g`, the larger-order valuation is `s=ν₂(g)<A`; hence the odd ratio `f` must be one modulo `2^(s+1)` by the equality of fixed moments. At gap four its residue modulo eight is three; at gap six its residue modulo four is three. Both follow from stabilization with `F=oddpart((g−1)!)`. At gap eight the residue modulo sixteen is seven for `A=4`, three for `A=5`, and eleven for all `A≥6`. This recovers the corresponding power-of-two exclusions from `TerminalOrderDigits.md` and also treats gap six.

## Prescribed finite masks

The constant coefficient is `W_1(C)=W_3(B)` with ordinary base `C` and exceptional base `B`. At the top the fixed moments satisfy `W_K(D)=f W_Q(E)`, where `D,E` are the bases on the smaller- and larger-terminal sides, respectively, and `f` is the odd part of the ratio of factorials. The derivation and the precise low binary blocks for both bases are in `TerminalFixedGrowth.md`.

In both gaps the common least fixed exponent is `A−1`. If `A≥32`, the first 31 fixed bits are zero and `FiveVelocityFixedPrefix.md` gives the claim. For `4≤A≤31`, each orientation of the two orders fixes both bases uniquely modulo every prescribed power of two. Let `s=ν₂(Q)<A`. Suppose the fixed bits at positions below `e` are known. Toggling position `e` in the larger-order base changes the top difference at bit `e+s`; toggling that bit on the smaller-order side contributes only at bit `e+A>e+s`. All still higher bits on either side are invisible at this step. After fixing that bit of the larger-order base, the constant identity gives the smaller-order bit at position `e`, since both singleton multipliers in the constant equation are odd. Each step is checked against both full congruences. The implementation uses positive fixed exponents, starting at position one.

When `A` is even and the ordinary terminal is the smaller order, both gaps are excluded modulo three even before lifting. Here `K≡1 mod 3` and `W_K(C)≡W_1(C)=W_3(B)≡1 mod 3`. At gap two, `Q≡0` and `f=K+1≡2`. At gap three, `f=(K+1)(K/2+1)≡0`. Neither top right-hand side is one.

The preceding unrestricted five-velocity computation classified all the candidate initial spectra, with 37 exact five-velocity possibilities left. To use its grade cutoff `76u`, additional care is needed for fifteen spectra already excluded without a fixed-base restriction. Some of their unrestricted initial tests use degrees above 76. For those spectra we apply the present prescribed-mask test at degree 76 as well. Every inherited four-times-degree exclusion is within 76 since the fifth velocity is at most `19u`. The receipt names every additional spectrum at the 76 cutoff.

For each required spectrum, the verifier fixes each mask to 41 binary digits and treats every higher bit as unrestricted. It tests every original rational normalization phase, solely with the coefficient equations in `verify-fifth-speed.cjs`. After a phase has closed using `H` fixed digits, any later pair of fixed masks agreeing modulo `2^H` reuses that certified exclusion. The zero-prefix certificates in `five-wide-check.json` supply valid initial entries for this cache. Coverage totals distinguish algebraic exclusions, newly solved systems and uses of a preceding completed phase. No test constrains the number of marks at a single velocity.

The earlier five-velocity enumeration and the additional traces only use coefficients through `76u`. A sixth or later velocity above that grade has no effect on them because all velocities are positive. The conclusion therefore also applies when arbitrarily many larger velocities occur.

The exact replay covers 50 spectra and 5,600 order/orientation cases. The modulo-three argument handles 1,400 of them. Phase lifting made 4,312 new solves over 3,269,916 prefix states and reused 63,056 completed phases. The largest prescribed word used 31 bits. Run `node verify-five-terminal-gaps.cjs` to compare every spectrum row against `five-terminal-gaps-check.json`.

## Reduction to finitely many orders at any fixed bit precision

For any fixed `g≥2` and requested `H≥1`, all orders with `A≥H+s+ℓ` impose the same pair of fixed masks below exponent `H`, or are all impossible, for each orientation. Here `s=ν₂(g)`, `ℓ=⌊log₂(g−1)⌋`, and the threshold may be increased to ensure `K>g`. Indeed the stabilized congruence in `TerminalFixedGrowth.md` gives `F W_g(E)≡1 mod 2^(H+s)`. The singleton update has valuation `e+s`, so the equation determines each bit `e<H`, and the constant equality determines the matching base at the same precision. The remaining smaller orders form a finite list. This observation allows a finite coefficient test to apply uniformly in moving cardinality at every prescribed gap.

## An effective fixed-base consequence

For any prescribed terminal gap `g`, suppose both fixed cardinalities are at most `r` and `K>g`. There is an effective finite list of all compatible fixed pairs, with no initial bound on their exponents. The fixed-support growth theorem bounds `A` in terms of `g,r`, and `K>g` gives `ν₂(Q)=ν₂(g)<A`. For each surviving order the two-equation bit procedure determines at most one pair. Stop if both integer identities already hold, if either cardinality exceeds `r`, or if the terminal equation is inconsistent. This terminates: otherwise one of the determined masks is infinite and eventually exceeds `r`, or both are finite and the two identities hold as integers.

An explicit height bound can also be used. Let `t=|C|+|B|` and `L=⌈log₂(8(f+1))⌉+t⌈log₂(Q+t)⌉`. After all fixed bits below the next occupied position `e` have been exposed, let `S` be the sum of the exposed exponents across both sides. At least one of the two current integer residuals is nonzero. Otherwise the exact prefixes already form the unique compatible pair, by the separated terminal valuations. Each unexposed term is divisible by `2^e`. The nonzero residual has absolute value at most `8(f+1)(Q+t)^t 2^S` by the deleted-subset estimate in the growth theorem. Thus `e≤S+L`. A stage adds at most two marks at that exponent, taking the sum to at most `3S+2L`. There are at most `t` stages, so every fixed exponent is at most `L(3^t−1)`. This additional bound applies whenever the two terminal valuations differ.

## Individual numerical supports

The same exclusion applies to a pair of finite canonical supports whose exponents have the form `Hv+e`. Take `D₀` as the larger of the two sums of the negative offsets' absolute values. If
\[
 2^H>2^{D_0}\max\{W_1((2^e)_{\rm ordinary}),\,
                            W_3((2^e)_{\rm exceptional})\},
\]
then after multiplication by `2^{D₀}` every coefficient of both moment polynomials is a nonnegative integer less than `2^H`. Equality at `X=2^H` forces equal individual coefficients by uniqueness of ordinary integer digits. Hence the six-velocity conclusion holds for such separated inputs with the stated terminal orders, multiplicities and fixed marks, at their actual finite heights. This is the direct numerical transfer of `MinimumBandTest.md`.

## Fixed runs

Regardless of the number of velocities, suppose both fixed bases have at most `r` runs of consecutive exponents. Then `A≤2r+7` at either gap. Put `h=A−1`, `X=2^h` and normalize each fixed exponent by subtracting `h`. When the larger terminal is ordinary, the first `h` exceptional bits are `−1/3 mod X`, alternating from offset zero. At gap three when the larger terminal is exceptional, the second exceptional block has residue `−8/3 mod X`, alternating from offset three.

At gap two with the larger terminal exceptional the large-base formula gives `M_B≡−1−2X mod X²`, with `M` the normalized binary mask. Here the low ordinary mask is `−3 mod X`. The normalized quadratic symmetric sums are `e₂(B)≡2/3` and `e₂(C)≡20/3 mod X`: the second is obtained from the full low block by deleting its weight two. Expanding the constant equation modulo `X³` yields
\[
 M_C\equiv 3M_B+X(12e_2(B)-2e_2(C))
      \equiv -3-34X/3\pmod{X^2}.
\]
The second ordinary `h`-bit block therefore has residue `−37/3=9+64(−1/3) mod X`. It alternates from offset six. In every orientation at least `ceil((h−6)/2)` one-bits within the prescribed alternating region are separated by intervening zeroes. They contribute that many different fixed runs, proving the bound.

The registered adjacent-support statement is credited to @kamijyojapan. These are constraints on unbounded affine collision families. The two signed residuals still allow other moving orders and isolated configurations.
