# Long prime-half chains modulo 19

Let $n$ be unitary perfect with 53 its unique repeated odd prime. Assume $v_2(n)\equiv2\pmod4$ and $v_{53}(n)=2^k t$ with $t$ odd. Suppose $t$ is divisible by $9r^a$, where $r$ is an odd prime other than 3, $a\ge1$, and $r\not\equiv1\pmod9$. Put $X=53^{2^k}$, with $k\ge2$. Consider the prime factors of the three cyclotomic components at indices $r^a,3r^a,9r^a$. If every seed among them that is nonidentity modulo 19 has prime halves at each of the first fifteen positive depths, **at least 288 distinct ordinary odd primes divide $n$**. For $k=24$ and $45\mid t$, the same assumption on indices $5,15,45$ gives **at least 576**.

If the fifteen-prime hypothesis holds also for the factors at indices 1, 3 and 9, that same example gives **54 distinct seeds, 864 ordinary path primes, and a binary valuation of at least 870**.

## Seed residues and distinct vertices

The unitary assumptions give $19\nmid n$ and closure under the full successor half of an ordinary prime divisor. Every prime $p$ of the odd primary part $R=(X^t+1)/2$ exceeds 5, differs from 53, and divides $n$. For $p\not\equiv1\pmod{19}$, the modulus-19 bound produces a composite by depth 16. Its table has a unique seed class with bound greater than 15, namely 10. A seed with fifteen prime halves must lie in that class.

The seed and fifteen halves give sixteen vertices. Each is a prime divisor of $n$, exceeds 5, and differs from 53 by the prime-prefix descent. If $z$ is the vertex at depth $i$, then $2^i(z-1)=p-1$, since every preceding vertex is odd. Hence $z\equiv 1+9\cdot 10^i\pmod{19}$. The number 10 is the inverse of 2 and has order 18 modulo 19. Equal vertices in depths 0 through 15 must have equal depths, and the integer identity then recovers equal seeds. This also proves disjointness across different sectors.

## Three components

Write $C_d=\Phi_{2d}(X)$ and $Y=X^{r^{a-1}}$. For $G(z)=(z^r+1)/(z+1)$, cyclotomic factorization gives
$$
 C_{r^a}=G(Y),\qquad
 C_{r^a}C_{3r^a}=G(Y^3),\qquad
 C_{r^a}C_{3r^a}C_{9r^a}=G(Y^9).
$$
Indeed $G(Y)=\Phi_{2r^a}(X)$, and cubing the argument of this polynomial introduces the factor with index multiplied by 3. Substituting the ninth power introduces both multiples. Equivalently the roots of $\Phi_{2r^a}(Z^9)$ have orders exactly $2r^a,6r^a,18r^a$, because $3\nmid 2r^a$.

Modulo 19, $53=-4$, and 4 has order 9 because $4^3=7$ and $4^9=1$ in this field. Since $k\ge1$ and $3\nmid r$, both $X$ and $Y$ therefore have order 9. Thus $G(Y^9)\equiv G(1)=1$, whereas $G(Y)\not\equiv1$ because $r\not\equiv1\pmod9$. The denominators are units, since elements of odd order cannot equal $-1$. All three components occur in $R$ as $9r^a\mid t$. The primary part is squarefree: it divides $n$, and it is coprime to 53, the only allowed repeated odd prime. Consequently prime factors of the product count distinct seeds.

All prime factors in this triple have residue 1 or 10 under the stated long-chain hypothesis. At least one has residue 10. If their number is $m$, then $10^m\equiv1\pmod{19}$, so $m\ge18$. The sixteen vertices from each such seed give the asserted 288. The same argument adds across disjoint triples indexed by distinct pairs $(r,a)$, since those index sets are disjoint and the shared primary part is squarefree.

## Exact residue costs

For a unit $c$ let $L(c)$ be its least nonnegative discrete logarithm to base 10 modulo 19. Each individual component needs at least $L(C_d)$ seeds of residue 10. The table gives the sum of the three minima, with rows indexed by $Y\bmod19$ and columns by $r\bmod9$.

| $Y\backslash r$ | 2 | 4 | 5 | 7 | 8 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 4 | 18 | 18 | 36 | 18 | 18 |
| 5 | 18 | 18 | 36 | 18 | 36 |
| 6 | 36 | 18 | 36 | 18 | 36 |
| 9 | 18 | 18 | 36 | 18 | 36 |
| 16 | 18 | 18 | 18 | 18 | 18 |
| 17 | 18 | 18 | 18 | 18 | 18 |

At $k=24,r=5,a=1$, $Y\equiv4$. The three logarithms are $7,17,12$, so their sum is 36 and $36\cdot16=576$. A component can have residue 1 and contribute a zero minimum. This is accounted for in every row. The counts are conditional lower bounds; equality or the existence of such prime chains is not asserted.

## The normalized triple at indices 1, 3 and 9

Whenever $9\mid t$, these indices form one additional triple, disjoint from all triples with $a\ge1$. The partial products are $(X+1)/2$, $(X^3+1)/2$, $(X^9+1)/2$. The last is one modulo 19. The first is nonidentity because $X$ has order 9. Apply the same logarithm argument after splitting these products into three components. For $X=4,5,6,9,16,17$ modulo 19 the sums of the three logarithms are respectively $18,36,18,18,36,36$.

At $k=24$ the normalized component residues are $12,13,5$ and their logarithms are $3,13,2$. Together with the sum of 36 at indices $5,15,45$, this gives at least 54 seeds under the all-long hypothesis on all six sectors. Their sixteen-vertex paths give 864 distinct prime divisors. The separate odd primes $3,5,53$ also divide $n$ and lie outside these paths, so $n$ has at least 867 distinct odd prime divisors. In the unitary balance, every odd prime component contributes at least one factor of two and the ordinary $3+1$ component contributes an additional factor. Thus $v_2(n)$ is at least the number of odd prime divisors. Since $v_2(n)\equiv2\pmod4$, it is at least 870.

For $r=5$ at $k=24$, the costs for exponents $a=1,2,\ldots$ repeat in the order $36,18,36,36,36,18$. Every block of six admitted exponents contributes 180 seeds beyond the normalized triple under the same all-long hypothesis. For $9\cdot5^s\mid t$, put $P=(0,36,54,90,126,162)$. The sum of the componentwise seed minima is $E(s)=18+180\lfloor s/6\rfloor+P_{s\bmod6}$. Thus the paths give at least $16E(s)$ distinct ordinary primes and $v_2(n)\ge16E(s)+6$.

Run `python3 -I verify.py` to reproduce all 30 residue pairs and 60 independent exact-integer cyclotomic factorizations (two exponents for each residue pair). The [Lean module](../../../../../../lemmas/NineteenLongChains.lean) and its [native kernel receipt](kernel.json) cover the seed class, disjointness under exact halving identities, factor-list bounds, and finite logarithm calculations. The cyclotomic and unitary interpretations are the mathematical argument above.

For native replay, run `python3 replay.py LEAN_BIN BUILD IMPORTS... --sources LEMMAS --receipt kernel.json` with the pinned Lean 4.33.1 binaries and compiled dependencies. Add `--module PowerFiveChainCounts` and the first build directory to the import paths to replay the six-block corollary.
