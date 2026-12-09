# Decimal scaling of a denominator-three plateau identity

The normalization theorem holds as stated. Suppose \(P,S\in\mathbb Z[X]\) give a genuine decimal plateau identity, with triangular input index \(P(10^k)/3\), triangular output \(S(10^k)(S(10^k)+1)/2\), input degree \(d>0\) and output-value degree strictly below \(2d\). Put \(a=[X^d]P\). For an integer \(h\ge0\), the single condition \(10^{dh}\mid a\) implies that the \(i\)-th coefficients of both \(P\) and \(S\) are divisible by \(10^{ih}\), for every \(i\). No coefficient size bound is required. This ordinary proof concerns an exact polynomial family; the original A087597 infinitude problem remains open.

## Both endpoint terms

Let \(B_i\) be the integer formed by a group of decimal difference digits, and \(E_i\) its signed value when each difference is upper input digit minus lower input digit. Write \(a_0\) for the units digit of the input word. The signed-word telescoping formula gives

\[
 B=5S(S+1),\qquad
 E=-a_0-\tfrac12P(P+3)+\tfrac12a^2X^{2d}.
\]

Indeed \((2P+3)^2\) has leading term \(4a^2X^{2d}\), and its remaining terms are \(9-8a_0-8E\). Thus \(E_0=-a_0-P(0)(P(0)+3)/2\) is the actual signed terminal word. Its unsigned partner is \(B_0=5S(0)(S(0)+1)\), whose artificial units digit is zero. At \(2d\) the two leading terms in \(E\) cancel identically. The strict plateau degree gives \(B_{2d}=0\), so there is no artificial top digit to pair. These identities, including the leading correction, persist under the substitution \(X\mapsto X/10^h\). [Signed-word identity](../pell/inverse-output-construction.md)

## What the signed decimal word preserves

The signed and unsigned group vanish together, since a lowest nonzero signed difference is one of \(\pm1,\dots,\pm9\). For a nonzero group let \(t\) be its number of trailing zero digits. For both integers \(A=E_i,B_i\), one has
\(\min(v_2(A),v_5(A))=t\). After removing \(10^t\), the two units digits agree up to sign modulo ten. A units digit even, equal to five, or prime to ten determines respectively the minimizing prime set \(\{5\},\{2\},\{2,5\}\). This proves equality of the sets, including ties; no equality of the larger valuations is needed.

Write a prime on a polynomial for this substitution, and use \(v_p(F)=\min_i v_p(F_i)\). At index \(i\), the common minimum drops by exactly \(ih\) on scaling. The minimizing prime set is unchanged there. The global least value is consequently the same for \(E'\) and \(B'\), and the primes attaining it are the same: take the union of the attaining sets at all indices with the global least value. The minimizing coefficients may be different at different primes. The comparison still gives the *same attaining prime* for the two polynomials, which the parity step needs. Zero coefficients contribute \(+\infty\) to both sides. If both polynomials vanish, no strictly negative finite coefficient valuation could arise from either square-product calculation below.

## Excluding a denominator

Coefficient Gauss valuations are additive on nonzero products. Divide each factor by the power of \(p\) attaining its least coefficient valuation. Both reductions modulo \(p\) are then nonzero polynomials, and their product remains nonzero. This rules out loss of the product minimum through cancellation.

Set \(\alpha_p=v_p(P')\), \(\beta_p=v_p(S')\), for \(p\) equal to two or five. If \(\alpha_p<0\), then \(v_p(P'+3)=\alpha_p\). Therefore \(-P'(P'+3)/2\) has valuation \(2\alpha_p-v_p(2)\). The units correction \(-a_0\) is integral. The scaled top coefficient \((a/10^{dh})^2/2\) has valuation at least \(-1\) at two and at least zero at five, by the hypothesis on \(a\). Both corrections have strictly greater valuation than the product. If \(\alpha_p\ge0\), the same lower bounds instead hold for all of \(E'\).

Should any \(\alpha_p<0\), the least valuation of \(E'\) is at most \(-2\) and must be attained at a prime with \(\alpha_p<0\). Pick any such attaining prime. Equality of the global minima and attaining sets gives \(v_p(B')=v_p(E')<0\) at this very prime. This forces \(\beta_p<0\), hence \(v_p(B')=2\beta_p+v_p(5)\). At two this valuation is even whereas \(2\alpha_2-1\) is odd. At five it is odd whereas \(2\alpha_5\) is even. Both alternatives are impossible.

It follows that \(v_2(E')\ge-1\) and \(v_5(E')\ge0\). A negative \(\beta_2\) gives \(v_2(B')=2\beta_2\le-2\), below both possible valuations of \(E'\). With \(\beta_2\ge0\), a negative \(\beta_5\) would give a negative minimum for \(B'\) attained exclusively at five; \(E'\) cannot attain a negative value at that prime. This proves integrality of \(P',S'\) at two and five. Every other prime was integral already, since only a power of ten was introduced as a denominator.

## Meaning of the representative

For a permitted leading coefficient \(a=u10^j\), \(u\in\{1,2,4\}\), take \(h=\lfloor j/d\rfloor\). The lower-shift pair \((P',S')\) has leading input coefficient \(u10^{j\bmod d}\). For every \(k\ge h\) its evaluations are \(P'(10^k)=P(10^{k-h})\) and \(S'(10^k)=S(10^{k-h})\). The integral-index condition descends as well, since \(P'(10^h)=P(1)\) and \(10^h\equiv1\bmod3\). This gives exact representatives for shifts at each *fixed degree*. It leaves the remaining primitive coefficients unrestricted in size and supplies no new simultaneous triangular family. I used no Lean runtime or official checker.

| Reviewed source | SHA-256 |
|---|---|
| [Decimal normalization](../fresh-positive/decimal-scale-normalization.md) | d12fbdd0aa03384457389c378b0d3ca8413f6ecb85bc862dfdfc4aa18a943550 |
| [Signed-word polynomial construction](../pell/inverse-output-construction.md) | 95680830159de041f3edcc0184154554d310a600be6d7757df26b77f439e142c |
