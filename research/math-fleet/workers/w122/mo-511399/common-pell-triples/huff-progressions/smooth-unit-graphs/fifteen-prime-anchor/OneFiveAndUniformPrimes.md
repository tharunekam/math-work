# Supported inputs on (1,5,c) and a uniform prime bound

Across every integer \(c>5\), exactly fourteen coefficients have three or more distinct positive integral inputs \(x\) for which \((1+x)(1+5x)\) has all its prime factors at most 47. The complete lists of inputs, with no support restriction, have sizes three on twelve curves, four on one curve and five on one curve. Consequently any six-input model with coefficient pair \((1,5)\) needs at least four inputs with a prime at least 53 in \((1+x)(1+5x)\).

| c | 47-supported inputs | All positive integral inputs |
|---:|:---|:---|
| 26 | 1, 4, 24, 97 | 1, 4, 24, 97, 17480760 |
| 56 | 3, 10, 168 | 3, 10, 168 |
| 96 | 3, 18, 168 | 3, 18, 168 |
| 176 | 3, 24, 34 | 3, 24, 34 |
| 191 | 1, 19, 37 | 1, 19, 37 |
| 1276 | 24, 168, 254 | 24, 168, 254 |
| 1481 | 7, 8, 39, 295 | 7, 8, 39, 295 |
| 2581 | 3, 11, 515 | 3, 11, 515 |
| 6401 | 39, 168, 1279 | 39, 168, 1279 |
| 23941 | 3, 35, 4787 | 3, 35, 4787 |
| 31621 | 3, 15, 6323 | 3, 15, 6323 |
| 54626 | 24, 97, 10924 | 24, 97, 10924 |
| 56581 | 3, 1155, 11315 | 3, 1155, 11315 |
| 68801 | 24, 39, 13759 | 24, 39, 13759 |

The support table comes from the complete rational \(S\)-unit computations of Rafael von Känel and Benjamin Matschke. For \(a=1,b=5\), the substitution \(z=(1+5x)/4\) gives \(1+z=5(1+x)/4\), and the denominator of \(z\) divides four. Testing the two orders of each row of the archived small-summand projection gives precisely 723 positive heights, including their square classes. [Author data and paper](https://bmatschke.github.io/solving-classical-diophantine-equations/) [The support projection](OtherCoefficientPairs.md)

The modular search checks 2,890,186 prefixes and retains 28,794 triples. The additional local moduli remove 1,785 and leave 27,009 distinct normalized systems. In 27,007 systems the regular continued-fraction and exponent proof gives 244,599 positive-norm representatives and 147,945,405 finite residue tests. Two systems require the principal-cycle matrix certificate. Their exact periods are 1,854,922 and 1,606,160. The conditional use of the compact certificate requires it to exclude every positive coefficient in its system. The ordinary records include all surviving integer coefficients. The final projection reverses the gcd normalization and checks the three original equations before each coefficient enters the table. The fixed-curve solver then recovers every positive ordinate. [Exponent and matrix proofs](UnanchoredThree.md) [Complete records](one-five-supported.json)

The same fixed-curve program also settles the separate primitive triple \((2,7,15853)\) obtained in the bounded search on 563 split elliptic curves from Rubinstein's database. Its sixteen square classes give exactly the three positive solutions \((x,y)=(27,66880),(720,9105679),(1562,29089125)\). [Full fixed-fiber receipt](rubinstein-2-7-15853.json)

Run the following from this directory to reconstruct the author-data projection, verify every exponent and matrix certificate, recompute the fourteen fixed fibers and independently replay the Rubinstein fiber.

```sh
node verify-other-coefficient-pairs.mjs --all --one-five
```

## Variable coefficients

For any fixed finite set of primes \(S\), there are only effectively finitely many ordered positive triples \(a<b<c\) with three different positive square inputs \(h\) supported on \(S\) in the first two factors. Both coefficients and all inputs vary in this statement. For a hypothetical sequence of six-input triples going to infinity, the theorem below gives a uniform lower bound for the necessary primes.

Write \(P(n)\) for the greatest prime factor of a positive integer \(n>1\), and \(L_j\) for the \(j\)-fold iterated natural logarithm on its positive domain. Stewart and Tijdeman's Theorem 2 gives an absolute effective constant \(\kappa>0\) with the following consequence for positive integers \(a\ne b\) and \(h\ne k\):
\[
 P((1+ah)(1+ak)(1+bh)(1+bk))
 >\kappa L_2\!\left(\max(a,b,h,k)\right).
\]
Indeed, interchange the two sides of the rectangle to put the largest entry first, then put its two opposite-side entries in decreasing order. These are exactly the hypotheses of their theorem, including an equality across the two sides. [Stewart and Tijdeman, Acta Arithmetica 79 (1997), Theorem 2](https://matwbn.icm.edu.pl/ksiazki/aa/aa79/aa79110.pdf)

Suppose three square inputs \(h_1,h_2,h_3\) are supported on \(S\). Applying the rectangle estimate to a pair containing the largest height gives an effective bound for \(M=\max(a,b,h_1,h_2,h_3)\) in terms of the largest prime of \(S\). For \(f(T)=\prod_i(1+h_iT)\) and \(D\) the squarefree part of \(\prod_i(1+ah_i)(1+bh_i)\), multiplication of the three square conditions gives \(f(c)=Dy^2\) in integers. The cubic has three distinct roots. The effective integral-point bound in the preceding paper gives \(\log c\le 12^{1000000}(1+M)^{48600}\). This bounds every coefficient by an effective function of \(S\). For any one of the resulting models the same cubic theorem on its original input curve bounds all of its integral inputs. [Explicit cubic bound and hypotheses](../../../arbitrary-small-inputs/MixedThreeInputs.md) [Bérczes, Evertse and Győry, Theorem 2.2](https://doi.org/10.5486/PMD.2013.5748)

More quantitatively, let \(Y\) be the largest prime occurring in the six first-two-factor values at any three square inputs. The preceding two inequalities give \(Y\ge\kappa L_3(c)-O(1)\) for every sufficiently large \(c\), with absolute effective constants: the cubic inequality implies \(L_2(M)\ge L_3(c)-O(1)\). Thus among any six marked inputs at least four individually satisfy \(P((1+ah)(1+bh))\ge\kappa L_3(c)-O(1)\), with no restrictions on the growth of \(a,b\). For either coefficient pair containing \(c\), the rectangle estimate directly forces at least five of the six individual two-factor products to have a prime exceeding \(\kappa L_2(c)\).

In particular at least eight of the eighteen entries \(1+ah,1+bh,1+ch\) at the six marks have a prime at least \(\kappa L_3(c)-O(1)\). To see this, count the pairs of small-prime entries in each row. There are at most two exceptions for the first pair of columns and at most one for each of the other two pairs. If a row has \(m\) small-prime entries, \(m\le1+\binom m2\). Summing gives at most ten small-prime entries, and at most four rows can contain two such entries. In particular at least two of the six rows have two separately rough factors. When one uses the threshold \(\kappa L_2(b)\), every pair of columns has at most one exceptional row, giving at least nine rough entries and at least three rows with two rough factors.

## Quantitative refinement for the rectangle

The same three rational approximations used in Stewart and Tijdeman's proof give a stronger asymptotic rate when one keeps the prime-height product in Matveev's estimate. Order the four varying entries as \(A\ge B>C\), \(A>D\), with rectangle products \(AB+1,AC+1,DB+1,DC+1\). Let \(Y\) be the greatest prime dividing their product and \(r\) the number of different primes in it. Set
\[
 T_1=\frac{B(AC+1)}{C(AB+1)},\qquad
 T_3=\frac{(AC+1)(DB+1)}{(AB+1)CD},\qquad
 T_4=\frac{(AB+1)(DC+1)}{(AC+1)(DB+1)} .
\]
Each exceeds one. Direct subtraction gives \(T_1-1\le1/A,\ T_3-1\le3/B,\ T_4-1\le1/(CD)\). In \(T_1\) the only possible extra rational factor beyond the primes of the rectangle is \(B/C\), of height at most \(\log B\). In \(T_3\) it is \(1/(CD)\), and \(T_4\) has no extra factor. All exponents of the rectangle primes are \(O(\log(2A))\). Thus with an absolute effective \(K>1\) we may put
\[
 V=K^{r+1}(r+1)^{9/2}\big(1+\log\log(3A)\big)
       \prod_{p\mid(AB+1)(AC+1)(DB+1)(DC+1)}\max(1,\log p).
\]
The real rational form of Matveev's bound applied to the three products gives successively \(\log(2A)\le V\log(2B)\), \(\log(2B)\le V\log(2CD)\), and \(\log(2CD)\le V\), after increasing \(K\) by an absolute factor. Factors equal to one are omitted. Therefore \(\log(2A)\le V^3\). In particular \(Y\to\infty\) with \(A\). Taking logarithms, the term \(\log(1+\log\log(3A))\) is \(o(L_2(A))\), and \(r\le\pi(Y)\sim Y/\log Y\). Consequently
\[
 L_2(A)\le(3+o(1))Y\frac{\log\log Y}{\log Y},
 \qquad
 Y\ge\left(\frac13-o(1)\right)\frac{L_2(A)L_3(A)}{L_4(A)} .
\]
The last step inverts an eventually increasing function. This proof uses only the original three ratios, Matveev's explicit rational inequality and the prime number theorem. [Original ratios, equations (10), (14), (16)](https://matwbn.icm.edu.pl/ksiazki/aa/aa79/aa79110.pdf) [Matveev's bound, Theorem 9.4](https://oerior.uniud.it/wp-content/uploads/2018/12/BugeaudMignotteSiksek2006a.pdf#page=21)

All coefficient and input variables may now grow. In any six-input triple, four of the six first-two-factor products have a prime at least \((1/3-o(1))L_3(c)L_4(c)/L_5(c)\), since \(L_2(M)\ge L_3(c)-O(1)\) for any three inputs. For either pair of columns containing \(c\), five of the six products have a prime at least \((1/3-o(1))L_2(c)L_3(c)/L_4(c)\). The same incidence count gives eight separately rough entries, and at least two rows with two separately rough entries, at the first threshold. Equivalently, each assertion holds with any fixed constant less than \(1/3\) for all sufficiently large \(c\).
