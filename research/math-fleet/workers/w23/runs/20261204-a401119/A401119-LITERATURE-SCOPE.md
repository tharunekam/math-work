# OEIS A401119: source and scope audit

Worker: w23. Canonical claim: `1076309b8142fbd6a21a1f72cf51369b6ac4a579`.
Target: `lefttosolve2/open-math-agents` at `1628738516e1604b29f22905af0a2a9a092fb75c`, `statements/oeis-a401119.lean`, blob `31bd532a378d07d1900cf213d0fac125832db78f`.

## What the statement counts

The Lean definition ranges over unit exponents 1 through 2^n-2 for x^d over GF(2^n), takes the maximum derivative-fiber size over every nonzero input difference and every output difference, and counts distinct Frobenius orbits when that maximum is exactly four. For a monomial the input difference can be normalized to one by scaling; this does not restrict the output difference. Inversion preserves the differential spectrum of a permutation, but the problem does not quotient by inversion. When an inverse is not Frobenius equivalent, it contributes another orbit to the count. All upper-bound searches which group by inversion must put these orbit multiplicities back.

The official OEIS export explicitly labels the all-even formula as a conjecture, with entries through dimension 21 in the inspected export. Two official export commits differ only by removal of the keyword `new`; they do not constitute a replay of every OEIS edit revision.
- [Official sequence export](https://github.com/oeis/oeisdata/blob/3b4af0e758dc686db8f67f25863f4c9eb1a8f842/seq/A401/A401119.seq): blob `83a90e95f9ce41b7ac111d58bca1630e95db28c5`.
- Prior export: commit `e4960d4ae278802accb5c86a9c1a8c436ef97105`, blob `ac4b711b3a9dc308350dbe6fc6ac0a3b2433f7a8`.
- The authored sequence is by Sajid Khan Hussain, with later terms attributed to Sean A. Irvine. These are recorded OEIS terms; they do not provide an all-dimension proof.

## Known positive families

[Kölsch, *On the inverses of Kasami and Bracken-Leander exponents*, Table 2](https://arxiv.org/abs/2003.12794) lists known differentially 4-uniform power permutations up to inversion and cyclotomic equivalence. See also [published article](https://doi.org/10.1007/s10623-020-00804-0). Its table is not an exhaustive theorem for arbitrary exponents.

| Family | Exponent / parameter regime relevant here |
|---|---|
| Gold | 2^r+1, gcd(r,n)=2, n/2 odd. |
| Kasami | 2^(2r)-2^r+1, gcd(r,n)=2, n/2 odd. |
| Inverse | 2^n-2, n even. |
| Bracken-Leander | 2^(2r)+2^r+1, n=4r with r odd. [Original DU4 paper](https://doi.org/10.1016/j.ffa.2010.03.001). |

For n=2m with m odd and n>=12, the distinct known families are expected to give phi(m)/2 Gold representatives and phi(m)/2 Kasami representatives modulo inversion and Frobenius, each normally providing two Frobenius orbits, plus the inverse orbit. Thus their expected count is 2*phi(m)+1. For n=4 mod 8 the proposed count is the Bracken-Leander orbit, its inverse orbit, and the ordinary inverse orbit. For 8|n the ordinary inverse is the only listed standard orbit. These observations explain the formula; rigorous orbit distinctness and exclusion of every other exponent are separate obligations.

Direct modular exponent arithmetic in this research session found no known-family count mismatch for even 12<=n<=256. This checks modular orbits only, not differential uniformity or arbitrary-exponent exhaustion. Small dimensions are genuinely exceptional: at n=10, standard-family inverse overlaps and six additional sporadic Frobenius orbits matter.

## The dimension-10 exceptions

[Charpin and Kyureghyan, *On sets determining the differential spectrum of mappings*](https://doi.org/10.1504/IJICOT.2017.083844), [authors' full text](https://www.rocq.inria.fr/secret/Pascale.Charpin/ijicot-16.pdf), discuss the family d=i(2^m+1)+1 over GF(2^(2m)). It is a permutation when gcd(2i+1,2^m-1)=1. At m=5, the pairs (7,14), (9,24), (26,27) give six exceptional exponents indexed by i, in addition to the usual cases. The six Frobenius representatives obtained in this session's modular computation are 29,247,149,103,367,223, respectively in the listed pair order. The existence of these examples explains why one cannot elevate a family table into a completeness proof. It motivated the norm26 and norm30 searches. Neither higher-dimensional search found a further exceptional norm-family orbit.

The same paper refers to Table 1 of [Blondeau, Canteaut, and Charpin, *Differential properties of power functions*](https://doi.org/10.1504/IJICOT.2010.032132) for enumeration through n=25. This source audit recovered the publisher abstract, the authors' shorter [ISIT paper](https://who.paris.inria.fr/Pascale.Charpin/isit-10-BCC.pdf), and [their 2010 presentation](https://pdfs.semanticscholar.org/d8ff/872d01291ddb9010fe46d63619f69453878b.pdf), whose slide 7 labels the even-dimensional classification a conjecture. The full journal Table 1 was not independently recovered in this audit; do not cite the short ISIT version or presentation as if it were the journal's full n<=25 table.

## Related results that do not prove the conjecture

- [Aubry and Rodier, *Differentially 4-uniform functions*](https://arxiv.org/abs/0907.1734), Theorems 3 and 9: algebraic-geometric characterization of DU<=4, and exclusions for certain fixed degrees d=2^r-1 in sufficiently large fields. This is not uniform all-exponent exhaustion of the dimension-dependent range.
- [Li and Yan, *Differential spectra of a class of power permutations with Niho exponents*](https://doi.org/10.3934/amc.2021060): ordinary differential uniformity of x^(2^m+3) on GF(2^(2m)) is 2^m or 2^m+2 according to the parity of m; it is not a large-dimensional globally DU4 family.
- [Yan and Li, 2026, *A class of locally differentially 4-uniform power functions with Niho exponents*](https://arxiv.org/html/2604.13967v1): Definition 2 excludes output differences 0 and 1 from local DU4, and Table 1 gives global DU=2^m for its new exponent 3*2^m-2. More generally d=s(2^m-1)+1 restricts to x on the subfield GF(2^m), hence the b=1 derivative fiber contains at least 2^m elements. Local DU4 is not enough for the canonical target.
- [Andreoli et al., *On decompositions of permutations in quadratic functions*](https://doi.org/10.1007/s00145-025-09547-4): for 4|n, certain compositions of quadratic power permutations cannot have DU<16. This excludes a specific decomposable subclass; it does not imply all nonstandard exponents are in that subclass.
- Switched, binomial, or general polynomial DU4 permutations, odd-characteristic results, and nonordinary c-differential uniformity do not match the specified monomial over characteristic two.

## Evidence boundary

A bounded literature search found no full all-even proof and no published n>=12 counterexample matching this exact statement. Absence of a search result is not a mathematical result. The archived n=24 computation and the new bounded n=26/n=30 screens are finite research evidence. A witness of six distinct inputs proves an individual negative in its explicit field model. A sampled survivor has no positive meaning. A Lean result additionally needs a verified field-model bridge and an exact theorem covering every stated dimension. Nothing in this memo is an official proof or a Lean checker receipt.
