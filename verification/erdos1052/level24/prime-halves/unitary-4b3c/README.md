# Prime halves of divisors of a unitary perfect number

Let $n$ be unitary perfect, let 53 be its unique repeated odd prime, and assume $v_2(n)\equiv2\pmod4$. Write $h_0=p$ and $h_{i+1}=\lfloor(h_i+1)/2\rfloor$. For every prime divisor $p>5$ of $n$ with $p\ne53$ and $p\not\equiv1\pmod{11}$, the first composite half occurs at an index from one through eight. This composite is greater than one and divides $n$. The bound applies at every dyadic level.

Suppose $v_{53}(n)=2^kt$ with $k\ge2$. Every divisor $C>1$ of $R=(53^{2^kt}+1)/2$ with $C\not\equiv1\pmod{11}$ contains such a seed prime. At level 24 put $X=53^{2^{24}}$. For odd $t$, the components $(X+1)/2$, $(X^5+1)/(X+1)$ when $5\mid t$, and $(X^7+1)/(X+1)$ when $7\mid t$ have residues 5, 9 and 6 respectively.

## Why the bound is eight

The unitary product is $2n=\prod_{q\mid n}(1+q^{v_q(n)})$, over prime divisors $q$. The component at 2 supplies 5. If 11 also divided $n$, the distinct components of 5 and 11 would both supply 3. This would make 3 a repeated odd prime. Thus $11\nmid n$. For an ordinary prime divisor $q>5$, $q\ne53$, the identity also gives $(q+1)/2\mid n$.

Along a prime prefix, no later prime is 5 or 53, since it would have predecessor 9 or 105. The only prime predecessor greater than five with half less than five is 7, whose half is composite. Thus whenever the first $j$ vertices are prime, $h_j\mid n$, $h_j>1$, and

$$2^j h_j+1=p+2^j.$$

If $p\not\equiv1\pmod{11}$, one of $2^0,\ldots,2^9$ is $1-p\pmod{11}$. A prime prefix reaching that index would put a multiple of 11 into $n$. Selecting the earliest failure gives a composite divisor among the first eight halves. The [two sharpness witnesses](sharpness/README.md) establish exactly which arithmetic hypotheses allow the first composite at step eight.

## Lean verification

The [core descent](../../../../../lemmas/PrimeHalfDescent.lean) uses the previously verified definition of an iterated half and elementary primality. Its [Linux compiler, independent kernel and axiom receipt](descent-receipt.json) is reproducible with [the replay script](replay_descent.py) on Lean 4.33.1 at commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.

[CanonicalHalves](../../../../../lemmas/CanonicalHalves.lean) derives exclusion of 11 and divisibility of ordinary halves from unitary perfection and the canonical component product. [SectorSeed](../../../../../lemmas/SectorSeed.lean) derives an ordinary prime from the actual 53-component. [UnitaryPrimeHalfDescent](../../../../../lemmas/UnitaryPrimeHalfDescent.lean) joins those facts and specializes them to the explicit level-24 components. The [canonical build request](request.json) and [checker](check.py) bind the sources to the original first reduction, Formal Conjectures and Mathlib. The complete canonical receipt is a separate check from the local core receipt.

Session **sess-20261209-0336-4b3c** extends the [existing component argument and arithmetic](../README.md). The global finiteness conjecture remains open.

## Components detected modulo 19

If 19 divided $n$, its ordinary component $19+1$ and the binary component $2^{v_2(n)}+1$ would supply two copies of 5. Therefore $19\nmid n$. The powers of 2 run through the 18 units modulo 19. A seed whose residue differs from one has its first composite half by depth 16. [Exact bounds for each seed residue](../../../../../lemmas/PrimeHalfNineteen.lean).

Let $X=53^{2^k}$ with $k\ge2$. For every odd prime $r\ne3$ with $r\not\equiv1\pmod9$, and each $e\ge0$ such that $r^{e+1}\mid t$ with $t$ odd, the cyclotomic factor

$$C=\frac{X^{r^{e+1}}+1}{X^{r^e}+1}$$

is nontrivial modulo 19. Indeed, $X\bmod19$ has order nine. Raising to $r^e$ preserves that order. A quotient congruent to one would imply $Y^r\equiv Y\pmod{19}$ for $Y=X^{r^e}$ and hence $r\equiv1\pmod9$. The [Lean proof](../../../../../lemmas/PrimeHalfNineteenSectors.lean) checks the six possible primitive ninth roots and the general divisibility by the component. In particular, every index $25,125,625,\ldots$ has a composite-half witness by this test. All these same components have residue one modulo 11. [Canonical application](../../../../../lemmas/UnitaryPrimeHalfNineteen.lean).

An odd composite half contains an ordinary pair or a power of 53, with at most one ordinary prime in the two small-support forms. The two-component restrictions give the universal lower bound 217 for such a half. [Factor classification and proof](PrimeHalfFactorSplit-source.md).

The six factors at indices 1, 3, 9, 5, 15 and 45 have a joint divisibility theorem when 45 divides the odd multiplier. [Six factors](long19/ThreeFactors.md). The [cold sector replay](nineteen-sectors-receipt.json) records the pinned compiler and independent kernel checks for the general modulo-19 sector classification.
