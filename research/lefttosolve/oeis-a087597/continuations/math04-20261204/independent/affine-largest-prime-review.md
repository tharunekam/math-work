# Independent review of the largest prime in an affine endpoint

I verified the joint-denominator theorem at the source revision below. Let \(U=a^2/(2d^2)\) with \(a>0,\ d>1,\ \gcd(d,10a)=1\). Assume the positive real adjacent-difference endpoint \(\Gamma(U)\) satisfies \(8\Gamma(U)\in\mathbb Q^2\). Write \(e^2\) for the part of its reduced denominator coprime to ten, with \(e=1\) allowed. For \(P=\max\{p:p\text{ prime},\ p\mid de\}\) and \(s=\max(v_P(d),v_P(e))\), the argument implies
\[
P\ge487,\qquad v_P(10^{P-1}-1)\ge 2s .
\]
The finite grid computations were reproduced both by running the author's script and by a separate exact histogram calculation. This conclusion is a necessary condition for a positive square endpoint. An unknown prime in \(e\) may exceed every prime of the given \(d\). A small or ordinary largest input prime alone therefore cannot exclude that input. The result supplies no triangular family, resolves no arbitrary-input infinitude claim and received no Lean or project-checker run here. [Reviewed theorem](../affine-positive/largest-prime-endpoint.md) · [Endpoint definition](../affine-positive/affine-construction.md)

## Why a translated grid really occurs

After discarding a finite prefix, the input remainder is a unit divided by \(d^2\). The denominator and numerator are reduced because \(\gcd(5a^2,d)=1\). In the output, shifting past the preperiod removes exactly the factors two and five from the denominator. Multiplication by eight affects no other prime. The square hypothesis forces each remaining valuation of the denominator to be even. The output tail therefore has reduced denominator \(e^2\). A constant all-nine difference tail has numerical value equal to a terminating expansion; its actual digit word remains stationary. The proof uses only constancy on that side in this case. For a nonstationary rational tail, first-digit and first-block partitions can use the usual half-open decimal intervals. After one fixed alignment, the first difference digit is the absolute difference of the first two input digits, and the next uses the second and third. This equality holds on every aligned shift.

Let \(L\) be the least common multiple of the two orders of ten, assigning order one to denominator one. Multiplication by ten acts on a unit numerator, so each rational tail has exactly the period of that multiplicative order. Suppose \(P\ge7\) divides \(L\). The shift \(H=L/P\) has order either one or \(P\) on each component, and at least one component has order \(P\). For denominator \(m\) the part supported on primes \(q<P\) has unit-group order coprime to \(P\): all prime divisors of \(q^{k-1}(q-1)\) are less than \(P\). Hence \(g=10^H\), with \(g^P=1\) modulo \(m\), is the identity on that entire part. Any component of order \(P\) requires \(P^h\mid m\), with \(h=v_P(m)\), and reduction modulo \(P\) also gives \(g=1\) modulo \(P\). For odd \(P\), the binomial expansion gives \(v_P(g^P-1)=v_P(g-1)+1\). Thus \(g=1\) modulo \(P^{h-1}\), and by coprimality \(g=1\) modulo \(m/P\). The \(P\) distinct orbit numerators all have the same residue modulo \(m/P\), exhausting the \(P\) points in that class. Dividing by \(m\) gives precisely a translated \(1/P\)-grid. Possible permutations or independent phases of the input and output grids do not matter to multiset comparisons.

## Large grids and the finite boundary checks

An interval of length \(1/B\) contains either \(\lfloor P/B\rfloor\) or \(\lceil P/B\rceil\) points of a translated \(1/P\)-grid, including at a half-open boundary. An active output grid contains at least \(\lfloor P/10\rfloor\) leading nines. On an active input grid only the two prefixes 09 and 90 produce a nine, so there are at most \(2\lceil P/100\rceil\). For \(31\le P\le100\) the lower bound is at least three and the upper bound is two. For \(P>100\), \(P/10-1>2(P/100+1)\). No single difference value can occupy more than eighteen distinct two-digit cells: difference zero has ten cells, and positive difference \(j\) has \(2(10-j)\). Hence the active input cannot have constant output for \(P\ge31\), since \(18\lceil P/100\rceil<P\). A fixed input has a single resulting difference digit and cannot feed an active output of that size.

I independently enumerated the entire phase interval by counting points in each decimal cell at the **left** edge of each phase interval. For a grid of size \(n\), a prefix of \(m\) digits with \(B=10^m\), and integer phase \(0\le c<B\), the number of points with prefix \(z\) is exactly
\[
\left\lceil\frac{n(z+1)-c}{B}\right\rceil-
\left\lceil\frac{nz-c}{B}\right\rceil .
\]
This counts \(0\le j<n\) satisfying \(nz\le Bj+c<n(z+1)\). Every possible translated phase is \(x_0\in[0,1/n)\); all prefixes are constant for \(x_0\in[c/(nB),(c+1)/(nB))\). This proves that the author's midpoints and my included left endpoints cover the same phases, including boundary cases. I transformed zero-padded three-digit labels to their two adjacent differences, aggregated counts per resulting two-digit label, and compared complete 100-entry histograms. All output profiles were nonconstant. The following counts agreed with the frozen receipt.

| Grid size | Input histograms | Output histograms | Constant input histograms | Shared histograms |
|---:|---:|---:|---:|---:|
| 3 | 305 | 100 | 20 | 0 |
| 7 | 479 | 100 | 0 | 0 |
| 11 | 500 | 100 | 0 | 0 |
| 13 | 499 | 100 | 0 | 0 |
| 17 | 496 | 100 | 0 | 0 |
| 19 | 492 | 100 | 0 | 0 |
| 23 | 497 | 100 | 0 | 0 |
| 29 | 500 | 100 | 0 | 0 |

These checks cover both grids active, input alone active and output alone active for all the remaining primes from 7 to 29. Consequently \(P\nmid L\) for every possible \(P\ge7\). The order of ten modulo \(P^{2s}\) divides \(L\) because one denominator contains that full prime power. It also divides \(P^{2s-1}(P-1)\). It is coprime to \(P\), so it divides \(P-1\). This gives the required depth \(2s\). Independently sieving the 90 primes in \([7,487]\) and multiplying by ten successively \(P-1\) times modulo \(P^2\) returned exactly 487. This lower bound does not assert that 487 occurs in a valid endpoint. [Program](../affine-positive/prime_grid.py) · [Recorded counts](../affine-positive/prime-grid.json)

## Pure powers of three

Write \(d=3^h,e=3^g\), with \(h\ge1,\ g\ge0\). The period exponents \(l=\max(0,2h-2)\) and \(m=\max(0,2g-2)\) in base three follow from \(v_3(10^t-1)=2+v_3(t)\). Both exponents are even. If \(m>0\) and \(m\ge l\), shifting by \(3^{m-1}\) makes the output an active three-grid. A fixed input cannot match its three different two-digit blocks. An active three-grid input cannot match it because the complete histograms above are disjoint. The twenty constant input histograms in that row cause no exception.

If \(l-m\ge4\), the shift \(3^{l-4}\) fixes the output and gives the input an 81-element orbit. The multiplier minus one has 3-valuation \(l-2=2h-4\), so all 81 numerators agree modulo \(3^{2h}/81\) and form a translated 81-grid. A two-digit prefix cell holds at most one point. A particular difference can occur at most eighteen times, contradicting stationarity.

If \(l-m=2\), the shift \(3^{l-2}\) fixes the output and gives a nine-grid input by the same order and valuation argument. My independent two-digit histogram calculation on all hundred phase cells produced exactly the constant differences \(\{0,1,5\}\) for grid size nine and no constant differences for grid size 81. This constrains **every sufficiently late actual output digit**, since the shift can begin at each later position. If \(m>0\), then \(m\ge2\), and shifting the output by \(3^{m-2}\) makes a nine-grid with nine distinct first digits. Each tenths interval is shorter than \(1/9\), so its nine digits cannot fit into the three allowed values. The remaining cases have \(m=0,\ l=0\) or 2, hence \(d=3\) or 9.

For \(d=9\) I directly divided every remainder \(5a^2\bmod81\) for all 54 reduced residue classes \(a\bmod81\). The reduced cyclic denominators were \(333333333,999999999,37037037\), each on eighteen classes; none is a square. For \(d=3\) all six reduced residues modulo nine give cyclic denominator one. The finite high-prefix argument in the pinned W07 source is needed here. After removing powers of ten from \(a\), odd \(a\ge5\) gives a terminal nonzero difference digit 5 at the hundredths place, so \(v_2(8\Gamma)=1\). For even \(a\ge8\) with \(10\nmid a\), the terminal tenths digit is nonzero modulo five and \(v_5(8\Gamma)=-1\). The remaining reduced values \(1,2,4\) give zero endpoint. This establishes the stated exclusion for positive endpoints. [Pinned small-denominator argument](../cyclic/pinned-w07/endpoints/endpoint-results.md)

## Frozen sources and run

| Source | SHA-256 |
|---|---|
| [Largest-prime theorem](../affine-positive/largest-prime-endpoint.md) | c1f780d8c15f6a5e67cd440246891650d5f38207c43f5c85d0eaf3defc431061 |
| [Decimal-grid program](../affine-positive/prime_grid.py) | 1896b4178a4e1ca40ce921bf18a15f73fd297787049754fa9e0d808290852b20 |
| [Decimal-grid receipt](../affine-positive/prime-grid.json) | c678040c167c3bbf46c272de67d19fc30af5418f91234c281af3a2e808937bcd |
| [Positive affine endpoint definition](../affine-positive/affine-construction.md) | e993cc09d920c6171504d5b7e0a8c377318c07a6e3e7abc23b4e294ec32629e5 |
| [W07 denominator argument](../cyclic/pinned-w07/endpoints/endpoint-results.md) | 2d4e7d0089c92417fa75b0ad6a66802fe910d00fd8687e06267b3b3a86dbbc73 |

The unmodified program exited zero with empty stderr and its stdout matched the archived JSON byte for byte. The independent left-endpoint count, sieve and direct small-denominator calculation also exited zero. This review covers the exact theorem revision in the table.
