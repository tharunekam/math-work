# A viable leading denominator outside 1, 3, 11 and 33 needs a Wieferich prime above 487

For the rational leading limit \(\alpha>0\) of triangular output indices considered in the preceding theorem, let \(q\) be its reduced denominator after removing 2 and 5. If infinitely many of the triangular targets have ordinary decimal preimages, then
\[
             q\in\{1,3,11,33\}
       \quad\text{or}\quad
             q\text{ is divisible by a base-ten Wieferich prime }p>487 .
\]
The conclusion includes every fixed rational polynomial output index with positive leading coefficient, regardless of degree or lower coefficients. This is a restriction on ordinary decimal preimages and therefore also on triangular inputs. It gives no assertion of existence in any surviving denominator. [Prime lifting and translated-grid theorem](RATIONAL_OUTPUT_WIEFERICH.md) · [Rational leading-period criterion](RATIONAL_OUTPUT_LEADING.md)

## Decimal rotations remove seven grid sizes

Use the complete translated \(M\)-grid in the multiplication-by-ten orbit of a unit \(r\bmod q^2\) from the previous proof. Let \(x=r/q^2\bmod1\), and \(y=Mx\bmod1\). For each of the thirteen candidate \(M\) the preceding computation gave the six-digit cells of allowed offsets \(y\). Every decimal rotation of \(x\) has the same necessary grid property. Hence every six-digit word in the periodic expansion of \(y\) belongs to the allowed set. As \(M\mid q^2\) and \(r\) is a unit, the reduced denominator of \(y\) is exactly \(D=q^2/M\).

Make the graph on the \(10^5\) five-digit strings, including strings with initial zeros. For each allowed six-digit offset word add the edge from its first five digits to its last five. Remove any vertex with no incoming or no outgoing edge, successively until stable. A periodic word and all its edges survive every deletion. The computation gives the following possible edges after pruning at the seven larger grid sizes.

| \(M\) | Remaining edges |
| ---: | --- |
| 17, 21, 33 | none |
| 19 | 777777 |
| 23, 91 | 888888 |
| 101 | 000000, 999999 |

Consequently \(y\) would have to be \(7/9\), \(8/9\), or 0 modulo one in the corresponding nonempty cases. For \(M=19,23,91\) this would give \(q^2=9M\), which is not an integer square. At \(M=101\) it would give \(q^2=101\). This leaves \(M\in\{1,3,7,9,11,13\}\). The pruning argument needs only that every recurrent edge survives. It need not identify all edges between distinct recurrent components.

## Restricting the candidates with factor 487

The previous theorem covers the case where 3 is the only possible base-ten Wieferich prime dividing \(q\). Suppose now 487 divides \(q\), and the only possible Wieferich prime divisors are 3 and 487. Direct modular exponentiation checks all primes \(p\le487,\ p\nmid10\). Only 3 and 487 satisfy \(p^2\mid10^{p-1}-1\), and both Fermat valuations are exactly two. The residues modulo \(p^3\) are 19 and 42,453,252 respectively. Because \(p\nmid(p-1)/\operatorname{ord}_p(10)\), these are also the valuations needed by the order-lifting formula.

In the finite prime-factor descent of the preceding proof add 487 as a possible exceptional root, along with 3 and the prime divisors of \(M\). Close the set under odd prime divisors other than five of \(l-1\). Use \(w_3=w_{487}=2\) and \(w_p=1\) elsewhere. The same coefficient-independent upper bounds on \(\nu_p(q)\), followed by recomputing the exact grid size, give the following 17 candidates divisible by 487.

| \(M\) | Possible \(q\) before testing offsets |
| ---: | --- |
| 1 | 487, 1,461, 4,383, 13,149 |
| 3 | 39,447 |
| 7 | 3,409, 10,227, 30,681, 92,043 |
| 9 | none |
| 11 | 5,357, 16,071, 48,213, 144,639 |
| 13 | 6,331, 18,993, 56,979, 170,937 |

## Exhaustive offset check

At each pair the offset \(y\) is a reduced fraction \(u/D\), \(D=q^2/M\). Every numerator in its multiplication-by-ten orbit must have a surviving six-digit offset prefix. Enumerate all candidate numerators by the disjoint half-open intervals
\[
       \left\lceil hD/10^6\right\rceil \le u
         < \left\lceil(h+1)D/10^6\right\rceil
\]
over surviving prefix cells \(h\). Exclude zero. A genuine periodic orbit has a least positive numerator \(u\). Testing only a candidate that could be this least element keeps every possible orbit. For a fast preliminary rejection inspect twelve successive multiplications by \(10^6\bmod D\), discarding a candidate whenever a residue is smaller than \(u\) or its six-digit word is forbidden. For each survivor prime to \(D\), test **every** rotation by ten until the numerator returns or a test fails. Thus a successful candidate would exhibit a complete viable offset orbit.

Across the 17 denominators, the first-stage intervals contain 475,121,351 numerators. Of these, 201,900 units remain after the twelve preliminary rotations and the minimum check. None passes the full rotation check. The largest \(D\) is 2,247,650,613. The executable enforces \(10^6D<2^{52}\), so products and reduced remainders are exact binary64 integers. A nonintegral quotient before floor or ceiling has distance at least the reciprocal of its denominator to any integer. Since the numerator is below \(2^{52}\), rounding error is strictly smaller than that distance. Exact integral quotients are representable. The per-denominator full counts are provided in the receipt.

Green_follow independently built the physical word list by traversing all ten million seven-digit input strings, then checked every unit orbit at all four \(M=1\) denominators. Their respective orbit counts were 487, 2,922, 26,298 and 236,682, all of exact length 486. Every orbit had a forbidden six-digit word.

W870 independently reproduced the surviving high-\(M\) edges and checked the prime-lifting, offset-minimality and arithmetic-exactness arguments. This extension and the preceding leading-denominator obstructions are ordinary proofs and exact computations. W125 previously studied the stronger simultaneous rational-period requirements in a prescribed-input construction and also exploited base-ten Wieferich restrictions. The present argument applies to arbitrary decimal preimages of the prescribed leading outputs. [Exact replay](rational-output-wieferich-487.mjs) · [Per-denominator receipt](rational-output-wieferich-487.json) · [Earlier W125 Wieferich work](https://github.com/tharunekam/math-work/blob/10c6121f255eb1c9949a64e682ded03cddce6b77/research/math-fleet/workers/w125/h2-no-lift/FOURTH_WIEFERICH.md)
