# A Wieferich prime is necessary outside three nonterminating leading denominators

Let \(\alpha>0\) be rational and let \(q\) be its reduced denominator with factors 2 and 5 removed. Suppose that there are nonnegative integers \(n_i\) and strictly increasing nonnegative integers \(t_i\) with \(n_i/10^{t_i}\to\alpha\), such that infinitely many \(T_{n_i}\) are adjacent absolute decimal differences of ordinary integers. Then
\[
 q\in\{1,3,11,33\}\quad\text{or}\quad
 q\text{ has a base-ten Wieferich prime divisor different from }3.
\]
A prime \(p\nmid10\) is base-ten Wieferich if \(10^{p-1}\equiv1\bmod p^2\). In particular this statement has no bound on the degree, lower coefficients or denominator of a fixed rational polynomial output index with leading coefficient \(\alpha\). As in the preceding leading-coefficient result, its proof uses ordinary decimal preimages, so it applies also to triangular preimages. [Leading-period criterion and finite census](RATIONAL_OUTPUT_LEADING.md)

## The uniformly spaced part of a decimal orbit

For \(q>1\), some positive decimal scaling of \(\alpha^2/2\) has the form \(u/q^2\) with \((u,q)=1\). The preceding leading-period criterion forces the entire cyclically repeated fractional word of this number to have physically admissible finite subwords. In particular the first six digits of \(r/q^2\) must be physically admissible for each residue \(r\) in the multiplication-by-ten orbit of \(u\bmod q^2\). Fixed prefixes stabilize because the limiting scaled leading rational is nonterminating.

For each \(p^a\Vert q\) put \(o_p=\operatorname{ord}_p(10)\), \(w_p=\nu_p(10^{o_p}-1)\), and \(d=\operatorname{lcm}_{p\mid q}o_p\). Define
\[
        M=\prod_{p^a\Vert q}p^{\max(2a-w_p-\nu_p(d),\,0)} .
\]
Each multiplication-by-ten orbit contains every residue \(r'\equiv r\bmod q^2/M\) at any one of its points \(r\). To see this, \(o_p\mid p-1\), so the odd-prime lifting identity gives \(\nu_p(10^d-1)=w_p+\nu_p(d)\). If this is less than \(2a\), powers of \(10^d\) have order \(p^{2a-w_p-\nu_p(d)}\) modulo \(p^{2a}\): indeed \(\nu_p((10^d)^j-1)=w_p+\nu_p(d)+\nu_p(j)\). This order is the number of residues equal to 1 modulo \(p^{w_p+\nu_p(d)}\), so all of those residues occur. When the valuation is at least \(2a\), the orbit is fixed at that prime power. The resulting orders for distinct primes are coprime. The Chinese remainder theorem on the exponent \(j\) therefore realizes every combination of these local residues simultaneously. Multiplying by a unit preserves the indicated congruence class. Dividing by \(q^2\) yields a complete translated \(M\)-point grid on the unit circle.

## A finite bound for the grid size

No valid difference word begins with 846, 847, 848 or 849. Reading an 8-step and then a 4-step leaves only digits 4 and 5, and neither can take a step of size 6 or larger. Thus the half-open interval \([846/1000,850/1000)\) is forbidden for the grid. Since every translated \(M\)-point grid meets any half-open interval of length at least \(1/M\), \(M<250\).

A six-digit check narrows this further. Use every fixed-width word, including leading zeros. For a digit \(j\), possible current input digits form a subset of \(0,\ldots,9\). Replace it by all digits at distance \(j\). Starting with all ten digits, exactly 258,745 of the million words lead to the empty set. For each such word \(h\) its forbidden interval is \([h/10^6,(h+1)/10^6)\). A translated \(M\)-grid avoiding their union exists precisely when multiplication by \(M\) of that union fails to cover the unit circle: every fiber of multiplication by \(M\) is one such grid. The image of the interval starting at \(h\) consists of the \(M\) consecutive half-open cells beginning at index \(Mh\bmod10^6\). This proves completeness of the executable's finite circular interval calculation, including exact endpoints. Since \(M\) is prime to ten, the only possibilities below 250 are
\[
                     1,3,7,9,11,13,17,19,21,23,33,91,101 .
\]
This is only a necessary real-offset condition.

## Bounding \(q\) when its only possible Wieferich divisor is three

Suppose that no base-ten Wieferich prime different from three divides \(q\). Then \(w_3=2\) if \(3\mid q\), and \(w_p=1\) for every other \(p\mid q\), because \(o_p\mid p-1\) and \(p\nmid(p-1)/o_p\). If \(p\mid q,\ p\nmid M,\ p\ne3\), the grid formula forces \(p\mid d\). Thus \(p\mid o_l\mid l-1\) for some larger prime \(l\mid q\). Following larger primes must terminate. All prime divisors of \(q\) consequently belong to the downward closure obtained by starting with the prime factors of \(M\) and with 3, repeatedly adjoining the prime factors of \(l-1\) other than 2 and 5. 

For this finite closure \(\mathcal P\) put \(D=\operatorname{lcm}_{l\in\mathcal P}(l-1)\). Then \(d\mid D\). At each \(p\in\mathcal P\) the grid formula gives
\[
          2\nu_p(q)\le w_p+\nu_p(D)+\nu_p(M)
\]
when \(p\mid q\), and an absent prime has exponent zero. Enumerate these finitely many exponents, requiring \(p\mid q\) if \(p\mid M\), then recompute the exact grid size. The candidates remaining before testing their decimal periods are listed below.

| \(M\) | Candidate \(q\) |
| ---: | --- |
| 1 | 1, 3 |
| 3 | none |
| 7 | 7, 21 |
| 9 | 9 |
| 11 | 11, 33 |
| 13 | 13, 39 |
| 17 | 17, 51 |
| 19 | 19, 57, 171 |
| 21 | 63 |
| 23 | 23, 69, 253, 759 |
| 33 | none |
| 91 | 91, 273 |
| 101 | 101, 303 |

The largest candidate is 759. The separately verified leading-period census through 1000 excludes every listed \(q>1\) except 3, 11 and 33. This proves the stated alternative. It offers a necessary condition only. A Wieferich divisor does not certify a physical or triangular preimage. [Census](RATIONAL_OUTPUT_LEADING.md)

The proof uses the classical prime-order lifting identity and exact finite decimal language computations. W125 previously used prime lifting and Wieferich restrictions for linked rational periods in prescribed polynomial input constructions. Here the obstruction comes from the uniformly spaced subset of the orbit of the **output leading coefficient**, and requires no polynomial input construction. W870 independently checked the CRT product, the endpoint convention, all six-digit counts and the prime-support bounds by a distinct implementation. [Earlier W125 period and prime restrictions](https://github.com/tharunekam/math-work/blob/10c6121f255eb1c9949a64e682ded03cddce6b77/research/math-fleet/workers/w125/h2-orbits/README.md) · [Earlier Wieferich obstruction](https://github.com/tharunekam/math-work/blob/10c6121f255eb1c9949a64e682ded03cddce6b77/research/math-fleet/workers/w125/h2-no-lift/FOURTH_WIEFERICH.md) · [Standalone grid and support replay](rational-output-denominator-grid.mjs) · [Exact receipt](rational-output-denominator-grid.json)
