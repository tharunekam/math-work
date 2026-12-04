# Bounded-degree discriminant growth cannot reduce full-window coefficients

Status: ordinary asymptotic corollary. This applies to fixed-field leading coefficients, not to configurations that remain below the separate field-asymptotic thresholds. No Lean verification or novelty claim.

Fix an absolute degree bound D. Let K/F run over quadratic extensions with F totally real, [K:Q]<=D, and at least one real place of F becoming complex. Allow any number of real split places. Put d=[F:Q], r=#complexified places, t=#finite ramified F-primes, and write D_K=|disc K|, D_F=disc F.

By the actual relative-norm realization in fixed complete regular windows (blob767075411ce27ede55cce1b0cf0453c77eb9b807) and the sharp archimedean inequality (blob40842b85cafd27e3f402fa2925a2a7262ce6bd19), the normalized liminf for balanced, equal-volume open Jordan masks is at least
\[
 \mathcal E(K/F)=
 (2/\pi)^r\sqrt{D_K/D_F}\;
 2^{1-t}\frac{\sqrt{\kappa_K E_{\rm in}E_{\rm ram}}}
                 {\sqrt\pi\,\kappa_F}.
 \tag{1}
\]
Here E_in=product of (1−q^(-2))^(-1) over inert F-primes, E_ram=product of (1−q^(-1))^(-1) over ramified F-primes. The asymptotic variable in the individual field is the common dilation of the full windows. The masks must be disjoint (or separately handled) for an admissible disjoint configuration; arbitrary deletion of o(n) points after forming full masks is allowed as proved in the companion.

As D_K tends to infinity with [K:Q] bounded,
\[
 \log\mathcal E(K/F)
 =\tfrac12\log(D_K/D_F)+o(\log D_K)
 \ \ge\ (\tfrac14-o(1))\log D_K .
 \tag{2}
\]
In particular these coefficients tend to infinity, not to zero. Over all extensions of bounded degree they are bounded away from zero: Hermite's finiteness theorem treats the remaining finitely many fields of bounded discriminant, and a fixed K has finitely many subfields.

### Proof

1. The classical bounded-degree Brauer–Siegel theorem gives
\(\log(h_LR_L)=\tfrac12\log D_L+o(\log D_L)\)
for fields L of bounded degree and D_L tending to infinity, without a normality assumption. The analytic class-number formula therefore gives \(\log\kappa_K=o(\log D_K)\). The roots-of-unity and archimedean factors are bounded at bounded degree. Likewise \(\log\kappa_F=o(\log D_K)\): apply the theorem on subsequences where D_F tends to infinity, using D_F<=sqrt(D_K), and use Hermite finiteness on the bounded-discriminant alternatives.

   A primary general result proving the relevant case is R. Griffon, P. Lebacque, G. Rémond, *Sur le théorème de Brauer–Siegel généralisé*, arXiv:2105.01023v3 (2024), Theorem A, printed pp.2–3. Their pp.1–2 also explicitly state the classical condition (C1) of bounded absolute degree. In Theorem A's notation \(\xi_{L/\mathbb Q}\le[L:\mathbb Q]!\), so bounded degree meets their complexity condition; such a discriminant-growing bounded-degree family is asymptotically bad with classical Brauer–Siegel ratio 1.
   https://arxiv.org/pdf/2105.01023

2. The number of finite ramified F-primes satisfies
\[
 t\le d\,\omega(N_{F/\mathbb Q}\mathfrak D_{K/F})
 \le d\,\omega(D_K).
\]
The first inequality holds because every ramified F-prime divides the relative discriminant, and there are at most d F-primes above each rational prime. Interpret the integer of norm 1 as contributing zero prime divisors in the unramified case. For integers n tending to infinity one has \(\omega(n)=o(\log n)\): if n has j distinct prime divisors then n>=product of the first j positive primes >=j!, so j/log n tends to 0 whenever j tends to infinity, while bounded j is trivial. Therefore \(t=o(\log D_K)\).

3. Since \(\zeta_F(2)\le\zeta(2)^d\), the inert product is bounded at bounded degree. At a ramified prime q>=2, \((1-1/q)^{-1}\le2\), so \(0\le\log E_{\rm ram}\le t\log2=o(\log D_K)\). All fixed archimedean factors in (1) also have bounded logarithm. Combining these estimates with step1 gives the equality in (2).

4. The relative discriminant identity \(D_K=D_F^2N\mathfrak D_{K/F}\) gives \(D_F\le D_K^{1/2}\), proving the displayed lower exponent.

This directly covers the mixed quartic signature (2,1), as well as fixed-degree CM fields. It does not require a generalized Brauer–Siegel hypothesis for arbitrary increasing-degree families. Nor does it provide a field-uniform error term in the individual relative-norm realization theorem.

### Optional broader sufficient input for the earlier growing-degree result

For the distinct increasing-degree, bounded-root-discriminant coefficient argument, the earlier proof required the generalized Brauer–Siegel residue identities for both the K and F families. Griffon–Lebacque–Rémond Theorem D supplies this unconditionally for asymptotically exact families contained in the solvable closure of a fixed number field; Proposition E treats families in the specified maximal pro-p extensions. Theorem A gives their broader Galois-complexity criterion. These are sufficient applications of that primary theorem, not an assertion of unconditional generalized Brauer–Siegel in all bounded-root-discriminant families.
