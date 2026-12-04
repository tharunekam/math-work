# Some representable integers require large restricted-square offsets

For every integer $B\ge2$ there is an explicitly constructible $n>B$, congruent to 7 modulo 8, that has a representation in Sun's form and whose every representation has $4^a9^b+4^c25^d>B$. Write
$$
 K=3(1+\lfloor\log_9 B\rfloor)(1+\lfloor\log_{25} B\rfloor),\qquad
 J=K+\lceil\log_2(9B+1)\rceil+1 .
$$
If $p_J$ is the $J$-th prime congruent to 3 modulo 4, one may take $n<9B+1+128p_J^{4K}$. The finite statement and this numerical bound require only elementary number theory.

As an asymptotic consequence, for every sufficiently large real $B$ there is a representable $n\equiv7\pmod8$ such that every representation in Sun's form has
$$
 S=4^a9^b+4^c25^d>B,\qquad
 \log n\le C(\log B)^2\log\log B .
$$
In particular, along an unbounded sequence of representable integers,
$$
 \min S>\exp\left(c\sqrt{\log n/\log\log n}\right)
$$
for an absolute $c>0$. Consequently no fixed power of $\log n$ gives a universally sufficient cutoff on the restricted-square sum. The construction supplies a representation of every integer it produces. It leaves the original universality question open.

**Proof.** Squares modulo 8 belong to $\{0,1,4\}$. For $n\equiv7\pmod8$ exactly three squares are odd and the remaining square is 4 modulo 8. Thus the exponents of 2 on the two restricted coordinates must satisfy $(a,c)\in\{(0,0),(1,0),(0,1)\}$. A restricted sum $S\le B$ also satisfies $b\le\log_9 B$ and $d\le\log_{25} B$. The set $\mathcal S_B$ of distinct possible sums therefore has cardinality $k=O((\log B)^2)$.

Choose $h$ least such that $S_* =9^h+1>B$. Then $S_*\le9B+1$ and $S_*\equiv2\pmod8$. For each $S\in\mathcal S_B$ choose a distinct prime $q_S\equiv3\pmod4$ with $q_S\nmid S_*-S$. At each stage at most $k-1$ primes have been used. Fewer than $\log_2(9B+1)+1$ primes can divide the positive integer $S_*-S$. Thus the first $k+\lceil\log_2(9B+1)\rceil+1$ primes congruent to 3 modulo 4 suffice. In particular, all primes are bounded by $p_J$. For the asymptotic estimate only, the prime number theorem in arithmetic progressions with fixed modulus 4 gives $q_j=O(j\log(2j))$ for the $j$-th such prime. All selected primes are consequently $O((\log B)^2\log\log B)$. [Prime number theorem for arithmetic progressions, DLMF §27.11](https://dlmf.nist.gov/27.11)

Require for each $q=q_S$ that
$$
 x^2+y^2\equiv S+q-S_*\pmod{q^2}.
$$
The right-hand side is a unit modulo $q$. Every unit $u$ modulo an odd prime $q$ is a sum of two squares modulo $q$. The squares and the differences $u-z^2$ form two subsets of $\mathbb F_q$ of size $(q+1)/2$, so they intersect. At least one resulting square coordinate is nonzero modulo $q$. Varying this coordinate by a multiple of $q$ realizes every lift of $u$ modulo $q^2$. This gives the required local pair.

Apply the Chinese remainder theorem to the two coordinates separately, requiring also $x\equiv1$ and $y\equiv2\pmod8$. Both coordinates have nonnegative representatives smaller than $M=8\prod_S q_S^2$. Set $n=S_*+x^2+y^2$. This displays an allowed representation, and $n\equiv7\pmod8$. For every $S\in\mathcal S_B$, its residual is $q_S\bmod q_S^2$. A sum of two squares divisible by $q_S\equiv3\pmod4$ must have both coordinates divisible by $q_S$, since $-1$ is a quadratic nonresidue. Thus no $S\le B$ can occur in any representation.

Finally, $B<n<9B+1+2M^2$. Since $M\le8p_J^{2K}$ this proves the explicit finite bound. As $B\to\infty$ the prime number estimate gives $\log M=O(k\log\log B)$, giving the first displayed height bound. Since $\log\log B\le\log\log n$ for large $B$, the second follows. Taking $B$ arbitrarily large supplies unbounded $n$.


## Constructing and verifying an example

The generator chooses the least available prime meeting each divisibility condition. It finds a pair modulo that prime by direct enumeration, corrects one nonzero coordinate to lift modulo the square, and applies incremental CRT to the coordinates. All steps terminate for every supplied integer $B\ge2$. The verifier checks the six explicit coordinates in the representation, independently enumerates the original four smooth exponents through the cutoff, then verifies either a modulo-8 obstruction or a supplied prime with exact valuation one for each distinct sum.

The checked example takes $B=10^6$. Its $n$ has 923 digits. Of the 1,047 distinct restricted sums through this cutoff, 955 are excluded modulo 8 and 92 by verified prime divisors, the largest of which is 1,063. The repository contains the exact decimal integer, the representation, and the list of 92 assignments in the JSON certificate.

~~~
python large_offset_certificate.py 1000000 > cutoff-1M-certificate.json
python verify_offset_certificate.py cutoff-1M-certificate.json
~~~
