# Affine inputs and polynomial terminal obstructions for A087597

The registered question asks whether infinitely many triangular numbers \(m\) have triangular adjacent-digit difference \(D(m)\). It remains open. This checkpoint studies fixed rational affine input indices and a separate necessary condition on varying terminal roots. [Original sequence](https://oeis.org/A087597) · [Earlier quartic and sextic constructions](REPAIR_FRONTIER.md) · [Prior archive merge](repair-publication-receipt.json)

## A lower bound on the largest prime in the two denominators

Let \(n=(a10^k+b)/d\), where \(a>0,\ d>1,\ \gcd(d,10a)=1\), on a phase where \(n\) is an integer. Put \(U=a^2/(2d^2)\) and let \(\Gamma(U)\) be the limit of \(D(T_n)/10^{2k}\). When \(8\Gamma(U)\) is a positive rational square, write \(e^2\) for the part of its reduced denominator coprime to ten. Let \(P\) be the largest prime dividing \(de\). For such a positive square endpoint,
\[
                       P\ \ge\ 56{,}598{,}313.
\]
The bound concerns the joint input and output denominators. An input denominator \(d\) smaller than this number can still have a larger output-denominator prime. [Largest-prime theorem](affine-positive/largest-prime-endpoint.md) · [Initial independent review](independent/affine-largest-prime-review.md) · [Prime-order descent](affine-positive/prime-order-descent.md) · [Independent descent review](independent/affine-prime-order-descent-review.md)

A prime-order shift of the decimal expansion forces a digit-frequency comparison on equally spaced points. The initial result shows that \(P\ge7\) must satisfy \(10^{P-1}\equiv1\pmod{P^{2s}}\), where \(s=\max(v_P(d),v_P(e))\). It also excludes a positive endpoint when only the prime three occurs. The descent bounds the exponent of each prime in terms of the orders at the others. If \(P=487\), it restricts \(d\mid81\cdot487\) and \(e\mid27\cdot487\). The sole outstanding input \(d=39{,}447\) required comparing periodic difference words at offsets 486 and 972. None of the 355,023 relevant rotation orbits had period dividing 486, accounting for all 258,811,767 eligible residues **in the largest-prime-487 case**. A separate modular sieve checked all 3,371,848 primes from seven through 56,598,313. Only 487 and 56,598,313 passed the depth-two congruence, and the first had been excluded. There is no positive example at the lower-bound prime in this checkpoint. [Digit-grid receipt](affine-positive/prime-grid.json) · [Chinese remainder computation](affine-positive/remaining-487.json) · [Prime sieve receipt](affine-positive/wieferich-bound.json)

## Exact exclusions for 43 input denominators

The cyclic digit test applies to an individual reduced input denominator, independently of the preceding joint bound. For the leading value \(U\), the remainder after its tenths digit is \(5a^2\bmod d^2\). On each multiplication-by-ten orbit, form the cyclic word of adjacent differences, including the edge from its last digit to its first. If its value as an integer is \(N\) and its padded length is \(L\), the prime-to-ten denominator of \(8\Gamma(U)\) is \((10^L-1)/\gcd(N,10^L-1)\). Changing the integer prefix or rotating the cycle preserves this denominator. A nonsquare denominator excludes all reduced numerators in that orbit. [Endpoint proof and scope](independent/affine-leading-denominator-review.md)

| Denominators examined | Eligible remainders | Relevant rotation orbits | Square cyclic denominators |
|---|---:|---:|---:|
| 37 new short-period denominators between 511 and 4,000, plus 9,999, 10,001 and 11,111 | 71,777,369 | 6,412 | 0 |
| 4,383, 13,149 and 5,357 | 38,460,825 | 133,925 | 0 |
| **43 distinct denominators** | **110,238,194** | **140,337** | **0** |

The first range uses \(\operatorname{ord}_{d^2}(10)\le6006\) and omits two previously exhausted denominators. Four controls appear separately in its receipt. For each of the 43 listed denominators and each fixed \(a,b\), only finitely many exponents can give triangular differences: the eventual difference on a phase is a rational quadratic polynomial, and infinitely many square discriminants would force its positive leading discriminant coefficient to be a rational square. This uses the earlier sparse-square lemma and gives no effective last exception. [Main receipt](affine-positive/cyclic-denominators.json) · [Three additional rows](affine-positive/wieferich-487-cycles.json) · [Additional-denominator review](independent/affine-487-denominator-review.md) · [Sparse-square lemma](pell/sparse-exponents.md)

For a supplied slope, intercept and compatible phase, the exact generator constructs the eventual input word from two repeated blocks and fixed ends, retaining the carries and joining digit differences. It computes the full output polynomial and tests its discriminant for a positive-slope square identity. Independent review checked the proof, reproduced the 108 archived profiles, and compared another 400 specializations with direct integer digit extraction. The examples gave no positive identity. [Construction and equations](affine-positive/affine-construction.md) · [Generator](affine-positive/affine_identity.py) · [Self-check receipt](affine-positive/affine-selfcheck.json) · [Generator review](independent/affine-generator-review.md)

## Polynomially varying terminal roots

For a nonconstant integer polynomial \(R\), only finitely many \(R(10^k)\) can be odd and satisfy the terminal signed-word condition for a triangular output. At large block widths the unsigned terminal word becomes a fixed polynomial in \(10^k\). Infinitely many successes force its discriminant to be a polynomial square, but the leading signed and unsigned words have incompatible valuation parity at two or five. The same argument covers rational polynomials that become integral after a fixed decimal substitution with an odd integral constant. It gives no last exceptional exponent and leaves irregularly varying terminals open. [Terminal obstruction](fresh-positive/terminal-polynomial-obstruction.md) · [Independent review](independent/terminal-polynomial-review.md)

These are ordinary mathematical results and exact computations. The registered infinitude statement still requires a proof. This checkpoint records no new Lean run, official checker verdict, publisher-ready proof or canonical upstream merge. [Exact new paths](affine-frontier-allowlist.txt) · [Content manifest](affine-frontier-manifest.json)
