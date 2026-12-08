# All moving offsets on the prime-index progression

Let $D=278460$, let $q$ be a prime, and let $p=Dq+1$. Consider all $m$ with $5\mid m+1$ and $m+1\mid p-1$. The associated choice is $x=(p+m)/5$. When $q>5$, every such scale $m+1$ divides $D$ or is $sq$ for some $5\mid s\mid D$. The former case comprises the 72 fixed offsets. We give an exact classification of the latter, including both registered divisor alternatives.

Put $t=1+D/s$, $C=(D+s)/5$, $m=sq-1$ and $x=Cq$. Every divisor of $Cq$ has the form $d$ or $qd$ with $d\mid C$, even if $q\mid C$. This follows by applying primality to $Cq=ab$ and cancelling $q$ from the side on which it occurs. We have $sq=1\bmod m$ and $p=t\bmod m$. Multiplication by $s$ sends a divisor $a=d$ to $sd$ and a divisor $a=qd$ to $d$ modulo $m$. Every such representative is positive and at most $sC$.

For a weighted or unweighted pair, multiply both terms by $s$. If $m>(t+1)sC$, their sum of positive representatives lies strictly between zero and $m$. Both alternatives therefore fail. The largest value of $(t+1)C$ over the 72 scales is 3,101,765,942 at $s=5$. For every prime $q\ge3101765943$ the inequality holds simultaneously at all scales. This includes the entire registered unbounded range $p>10^{17}$. The Lean source proves both divisibility exclusions at the literal original $5x-p$, the inequalities $p<5x\le3p$, and the fixed-or-moving classification.

The remaining finite calculation admits a simpler exact enumeration with no loop over $q$. Let $a,b$ range over positive divisors of $C$ and let $w$ be 1 or $t$. The moving offset admits divisors precisely when $m=sq-1$ divides one of
\[
 a+wb,\qquad sa+wb,\qquad a+swb .
\]
The first expression covers the common-factor cases. In the two mixed cases multiply the congruence by $s$. Conversely, $s$ is a unit modulo $m$ and $sq=1\bmod m$, so each divisibility gives the original positive pair, taking $qb$ or $qa$ as appropriate.

There are 369,162 distinct sums when counted separately by scale and 276,410 different positive integers overall. Factoring these sums, enumerating all their divisors $m$, and screening $(m+1)/s$ for primality leaves 2,052 qualifying divisor records at exactly **170 distinct prime indices**. The largest is 516,971,201. Every reported positive witness is checked again against the original equality $5x-p=m$, both bounds, the two divisibilities by $x$, and the unweighted or weighted divisibility using exact integer arithmetic.

**None of the 170 primes produces a denominator passing all 25 literal registered masks.** Four masks already remove all 170: filter by moduli 23, 19, 43 and 37 in that order and 20, 6, 1 and 0 indices remain. Thus for every prime index passing the masks, a successful choice from the entire divisor-of-$p-1$ family must come from a fixed offset. This is an obstruction for this class of chosen $x$; the full registered problem permits other choices.

Reproduce the enumeration with `node moving-offsets.mjs > recomputed.json` and compare with `moving-offsets.json`. The 25 masks are transcribed as decimal strings from original reduction blob 2150a04f5e8de94335121fa6b1e97b2f2e2515d3. The large-index restriction is a separate symbolic Lean source. The exhaustive 170-index classification is certified computationally.

## Composite indices and an independent exact check

For arbitrary integer indices k ≥ 2, take the two endpoint forms to be d and kd for positive divisors d of C. The prime-factor proof is unnecessary for this restriction. Exactly 1,199 indices have any positive endpoint-form pair, the largest being 1,550,860,694. The five registered masks for 19, 23, 29, 47 and 83 already exclude all 1,199. Thus, at every masked composite-index input, any witness at a moving offset requires at least one selected divisor outside these endpoint forms. At the original unbounded cutoff the Lean source proves this necessity symbolically for every index.

The independent verifier uses raw representatives d and sd, producing 471,292 per-scale numerators. If z=(sk−1)e then either sk−1 or e is at most the square root of z. The first belongs to the arithmetic progression −1 modulo s and the second to −z modulo s. Scanning the two small progressions takes 14,916,823 integer divisibility tests, with no factorization of candidate numerators. It recovers precisely the same list of 1,199 indices and the same 170 primes. Run `node moving-offsets-hyperbola.mjs` to reproduce its full result.

## All-size kernel certificate

`MaskedMoving.lean` lifts the numerical obstruction to every index at every size under the exact 25 registered masks. It imports the existing accepted `RangeSixteen.lean`. For small inputs the original bitmap theorem forces a nonempty lookup at one of the older 13,824 keys. A structural induction on that same search tree justifies checking only keys below each scale-specific upper bound. Across the 72 scales, precisely 1,179 nonunit keys and 3,906 scale–index combinations need direct testing. There are 3,552,960 ordered residue pairs; each is tested against the unweighted and weighted congruences. Larger inputs follow from the symbolic representative bound. Each divisor list is certified using the prime factorization of its scale constant. The accompanying independent replay takes the official older Lean source as its input.
