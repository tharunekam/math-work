# The strict class component for the coefficient-two elliptic covers

Let (M) be the degree-45 marked-matching field, (F) the degree-36 natural/outer compositum, and (S) the places over (2,3,5,509). Let (D(M)) be the quadratic Hecke characters unramified everywhere and split at every real place and every place in (S). Put (c=\dim_{\mathbf F_2}D(M)). The previously verified exact two-Selmer dimensions for the two elliptic covers are both (8+c).

**If (D(M)) is nonzero, every nontrivial character (\chi\in D(M)) has a nontrivial Hecke (L)-zero with**
\[
 \Re\rho>\tfrac12+10^{-5},\qquad \tfrac18<|\Im\rho|<64.
\]
**Consequently both full two-Selmer dimensions equal eight under the Riemann hypothesis for the quadratic Hecke functions attached to these strict characters.** The rectangle implication is unconditional. It suffices to rule out zeros in this rectangle for the stated characters. No assertion about zeros elsewhere, Dedekind zeta functions of arbitrary extensions or other Hecke characters is required for the implication.

Two unconditional arithmetic bounds are (c\le130) and, if (c\ge3), the full sextic splitting field has an infinite ordinary unramified 2-class tower. These results leave the unconditional value of (c) open. Even if (c=0), the Mordell–Weil ranks need not equal eight. None of these statements excludes the known overlap at centers ((7,8)) or resolves the original disjoint equal-LCM problem.

## Relations on the Hecke character

All characters in (D(M)) are in the mod-two Steinberg summand. The previously certified orbit correspondences identify this summand isomorphically with the projected strict character group of (F). At a rational prime outside (S), partition the 36 and 45 embeddings into Frobenius orbits. For an equivariant relative correspondence let (C(j)) be the source embeddings above a target embedding (j). The matrix transporting the unramified bit on a source orbit (i) of length (f) to the bit on a target orbit (J) of length (l) has entry
\[
             l\,|i\cap C(j)|/f\pmod2,\quad j\in J.
\]
Indeed the compositum orbits each have length (f/\gcd(f,l)) under the (l)-th Frobenius power, and restriction multiplies the unramified bit by (l/\gcd(f,l)). The finite-residue-field norm preserves a quadratic character bit. The program checks integrality and invariance under the choice of (j). The return correspondence composed with the forward one is the idempotent (e) on source squareclasses. Every actual source localization belongs to the fixed space. At an unlabelled prime the ordinary sextic Frobenius cycle type gives both induced permutations, up to simultaneous conjugation. Only the multiset of signs at each residue degree is needed there.

The 1,426 retained algebraic integers each give a relation on the bits of a strict character of (F), because its principal ideal has trivial character and its primes above (S) split. `valuations.gp` reconstructs the maximal order, checks each exact norm, completely factors it outside (S), and computes the valuation at every prime ideal above its rational support. `labels.gp` identifies these prime ideals with their individual 36-orbits by actual reductions of the natural root and the five-matching pentad invariant of the outer root. The 584 rational primes encountered all have six distinct pentad residues. The exact Frobenius orbit matching is independent of a choice of root ordering after coherent permutation. The checker tests all 720 permutations to verify that each source orbit partition determines the target partition. The same relative correspondence acts throughout.

There are 2,892 source-localization bits before principal relations. The 1,426 independent relations couple different rational primes. Row reduction modulo two removes the pivots, giving each 45-side sign bit as a linear functional of residual variables. For each fixed rational prime, all locally possible assignments to the remaining distinct linear coordinates are enumerated; their dimension is at most sixteen. The calculation keeps the signed counts (s_f=\sum_{N\mathfrak p=p^f}\chi(\mathfrak p)) simultaneously over all residue degrees (f). It permits the residual variables at different primes to be chosen independently **after** imposing the global relations. Minimizing with that further freedom gives a valid lower bound on the prime sum for every genuine strict character. At the four (S)-primes all signs are positive. This argument requires no completeness assumption on the principal relations or on a factor base.

## The explicit formula with certified endpoints

Set (L=23/2). The compact even kernel used in the calculation is zero for (|x|>L), and for (0\le x\le L) it is
\[
 f(x)=(1-x/L)\cos(\pi x/L)+\frac{\sin(\pi x/L)}{\pi}.
\]
It is the autocorrelation of (g(x)=\cos(\pi x/L)\mathbf1_{|x|\le L/2}), divided by (\int g^2=L/2). Thus its real Fourier transform is nonnegative. Also (f(0)=1), (f\ge0) and (f'(x)=-(\pi/L)(1-x/L)\sin(\pi x/L)\le0). It satisfies the regularity and bounded-variation hypotheses of the Weil–Poitou explicit formula. Use the normalization of Belabas, Diaz y Diaz and Friedman, *Small generators of the ideal class group*, §2, equation (3). [Primary source](https://www.math.u-bordeaux.fr/~kbelabas/research/OnBach.pdf)

Write (D_M=2^{64}5^{50}509^{18}), (n=45,r_1=9,r_2=18). For a nontrivial ordinary quadratic class character its completed (L)-function is entire, has trivial finite conductor and has trivial signature characters. The formula gives
\[
 \sum_{\rho}\Phi(\rho)=\log D_M-n(\gamma+\log(8\pi))-r_1\pi/2
 +\int_0^\infty(1-f(x))\left(\frac n{2\sinh(x/2)}+\frac {r_1}{2\cosh(x/2)}\right)dx
 -2\sum_{\mathfrak p,m\ge1}\log N\mathfrak p\,(N\mathfrak p)^{-m/2} f(m\log N\mathfrak p)\chi(\mathfrak p)^m.
\]
Here the prime-ideal index runs through all primes of (M) and (m) is a positive integer. There is no pole term for this nontrivial character. Every even power has sign (+1). The full contribution of odd powers grouped by (p,f) uses the simultaneously permitted (s_f). All 9,476 rational primes with (\log p<L) are covered, using the exact sextic Frobenius and ramified local data. The source prime table contains every rational prime up to 200,000, checked by an independent integer sieve, and (\log 200000>L).

| Explicit formula term | Rigorous bound |
|---|---:|
| Signed prime sum including its factor two | at least 71.534292222997716571688918 |
| Both positive archimedean integrals together | at most 19.253043679040159088293847 |
| Discriminant, archimedean constants and integrals | at most 71.071091974521392811199791 |
| Negative of the zero sum | at least 0.463200248476323760489127 |

The interval program uses fixed-point integer interval arithmetic at scale (10^{24}). Correctly rounded Decimal logarithms and exponentials receive an additional outward rounding step. It bounds π by Machin's alternating arctangent series, and γ from below using (H_{100000}-\log(100001)>0.57721). Sine and cosine are evaluated by their Taylor series on ([0,\pi]), with both remainders less than one scale unit. In the archimedean integral the increasing factor (1-f(x)) and decreasing weight are bounded at opposite endpoints on a mesh (1/1024). On the first cell (1-f(x)\le\pi^2x^2/(2L^2)) gives a finite bound at zero. Beyond (L) both weights together integrate to at most (2(n+r_1)e^{-L/2}/(1-e^{-L})). These are rigorous one-sided inequalities. With all zeros on the critical line, every term on the left is nonnegative by the autocorrelation identity; the displayed negative upper bound therefore rules out such a nontrivial character under its Riemann hypothesis.

## Localizing the analytic alternative

For complex (z=\Im\rho-i(\Re\rho-1/2)) the full transform is
\[
 \Phi(\rho)=\frac{8\pi^2L\cos^2(Lz/2)}{(\pi^2-L^2z^2)^2}.
\]
The removable singularities are understood by continuity. This follows by squaring the Fourier transform of (g). For (|t|=|\Im\rho|\ge64), (0<\Re\rho<1) gives (|\cos(Lz/2)|\le\cosh(L/4)<10) and (|\pi^2-L^2z^2|\ge0.99L^2t^2). Hence (|\Phi(\rho)|<6/t^4).

For clarity, a uniform bound on the number of zeros needed here follows from the completed Hecke logarithmic derivative. Put Λ for the entire completed ordinary unramified (L)-function. The order-one product, grouped in pairs about (s=1/2), gives
\[
    \sum_{\rho}\Re\frac1{2-\rho}=\frac{\Lambda'}{\Lambda}(2).
\]
Indeed (\Lambda(1/2+z)) is even or odd by its functional equation and self-duality. Grouping (z_0,-z_0) in the canonical product leaves a product of (1-z^2/z_0^2), together with the possible central factor. The residual linear exponential is constant by parity. Logarithmic differentiation at (s=2), pairing complex conjugates too, gives the stated identity. The completed factors are (D_M^{s/2}\Gamma_{\mathbb R}(s)^{r_1}\Gamma_{\mathbb C}(s)^{r_2}L(s,\chi)). Both gamma logarithmic derivatives are negative at 2 by (\psi(1)=-\gamma) and (\psi(2)=1-\gamma). Moreover
\[
 |L'/L(2,\chi)|\le -\zeta'_M/\zeta_M(2)\le n\sum_{j\ge2}(\log j)/j^2<2n.
\]
The Euler product and (\sum_{\mathfrak p\mid p} f_{\mathfrak p}\le n) give the middle inequality. The last bound follows by comparison with the integral after the first term. Since (\log D_M/2<119), this gives (\sum_\rho(4+t^2)^{-1}<210). In particular there are fewer than (210(4+64^2)) zeros of absolute height at most 64, with multiplicity.

The total absolute contribution above height 64 is less than (6\cdot210(1+4/64^2)/64^2). At (|t|\le1/8), the cosine in the real part of the defining integral is positive on the full support, so all those terms are nonnegative, including every possible real exceptional zero. For a zero within (\epsilon=10^{-5}) of the critical line, the difference between (\Re\Phi(\rho)) and the nonnegative value on the line is bounded by
\[
 2\int_0^L f(x)(\cosh(\epsilon x)-1)dx\le \epsilon^2L^3\cosh(\epsilon L)/3<510\epsilon^2.
\]
If every zero at intermediate heights lay this close to the line, the negative contribution from all zeros together would be smaller than (5764359699/16384000000<0.352), contradicting the certified margin above. Functional-equation symmetry places one offending zero to the right of (1/2+10^{-5}). This proves the unconditional rectangle claim. No zero in that rectangle has been computed.

## The unramified tower forced by three independent characters

Let (\Omega) be the sextic splitting field with group (G=S_6), let (P=\operatorname{Gal}(\Omega/M)), and write (V=e\mathbf F_2[G/P]). Restriction of (D(M)) to (\Omega^\times/\Omega^{\times2}) is injective. Indeed if (a=u^2\in M^\times) for (u\in\Omega), every (h\in P) sends (u) to a sign times (u). Thus (\prod_{g\text{ five-cycle}}g(u)) is (P)-fixed: conjugation permutes the 144 factors and the sign occurs an even number of times. This makes (e[a]) a square in (M). Every (a\in D(M)) already lies in the image of (e).

For each character its conjugates on (\Omega) give a map of (G)-modules (V\to D(\Omega)) by linear extension of the map taking the identity coset to the restricted character. The map on the full permutation module factors through (V) since the character is (e)-fixed. These maps, for an independent basis of (D(M)), are linearly independent because evaluation at that coset recovers the independent restrictions. The orbit computation verifies that (V) has dimension 16 and the span of its 720 action matrices is the entire 256-dimensional endomorphism algebra over (\mathbf F_2). Thus (V) is simple, with endomorphism field (\mathbf F_2). The image of the direct sum of the (c) maps is isomorphic to (V^c): a kernel in the semisimple direct sum would contain a simple copy whose components gave a nontrivial linear relation among those maps. Consequently (\Omega) admits a degree (2^{16c}) elementary abelian extension unramified at every place and split at all primes over (S). This extension is Galois over (\mathbf Q), since the character subspace is (G)-stable. The test also verifies that restriction of (V) to the order-16 Sylow subgroup is regular, though this is unnecessary for the dimension claim.

The degree-720 field (\Omega) is totally imaginary since the natural sextic has no real places. Its ordinary class group therefore has 2-rank at least (16c). The Golod–Shafarevich criterion for the empty ramification set gives an infinite ordinary 2-class tower whenever the ordinary 2-rank is at least (2+2\sqrt{0+360+1}=40). Thus (c\ge3) suffices. The stated splitting above (S) applies to the explicit elementary first extension; further stages of the ordinary tower may have nonsplit (S)-places. The actual finiteness of this tower is unknown here. [Hajir and Maire, *Subextensions of class field towers*, Theorem 2.1](https://doi.org/10.1006/jabr.2001.9079)

## An unconditional finite bound

Every class of (\operatorname{Cl}_S(F)/2\operatorname{Cl}_S(F)) has a representative integral ideal of norm at most the ordinary Minkowski bound (B=(4/\pi)^{18}\,36!\sqrt{|D_F|}/36^{36}), by projecting an ordinary ideal class. A representative of minimal norm is squarefree and avoids all (S)-primes and the 569 previously certified individually principal-modulo-(S) primes. Otherwise canceling a square ideal or one of these omitted prime ideals gives a smaller representative. Let (s=28/25). The number of eligible ideals of norm at most (B) is at most (B^s\prod_{\mathfrak p\text{ eligible}}(1+N\mathfrak p^{-s})). For rational primes up to 200,000 the local product uses the complete verified residue degrees after removing those excluded ideals. For larger rational primes it is bounded by the corresponding tail of (\zeta(s)^{36}). The code bounds (\zeta(s)) above by its first 8,192 terms plus (8192^{1-s}/(s-1)), then removes the first 17,984 rational Euler factors with outward rounding. This gives (\log_2|\operatorname{Cl}_S(F)/2\operatorname{Cl}_S(F)|<130.311). Since (D(M)\simeq eD(F)) embeds in the dual of this quotient, (c\le130) unconditionally.

## Reproduction and scope

Run from this directory with Python 3.12 and PARI/GP 2.17.2. Every algebraic integer and every complete outside-(S) valuation is supplied. The finite explicit-formula proof uses neither an unfinished number-field class-group computation nor numerical (L)-values. The Fourier and zero-count arguments explicitly identify the remaining analytic input.

    sha256sum -c STRICT_SHA256SUMS
    sha256sum -c DEPENDENCIES.sha256
    gp -fq -s 165M valuations.gp > /tmp/strict-valuations.jsonl
    cmp /tmp/strict-valuations.jsonl valuations.jsonl
    gp -fq -s 165M labels.gp > /tmp/strict-labels.jsonl
    cmp /tmp/strict-labels.jsonl labels.jsonl
    python explicit_bound.py > /tmp/strict-explicit.json
    cmp /tmp/strict-explicit.json explicit.json
    python zero_window.py > /tmp/strict-window.json
    cmp /tmp/strict-window.json zero_window.json
    python steinberg_tower.py > /tmp/strict-tower.json
    cmp /tmp/strict-tower.json tower.json
    python class_bound.py > /tmp/strict-class-bound.json
    cmp /tmp/strict-class-bound.json class_bound.json

Require zero exit and empty stderr for all computational replays. The existing `prime_data.gp` in the arithmetic packet reconstructs the prime table through 200,000. Its certified projector, field identifications, individual principal ideals and two-Selmer dimension inputs are bound by `DEPENDENCIES.sha256`.
