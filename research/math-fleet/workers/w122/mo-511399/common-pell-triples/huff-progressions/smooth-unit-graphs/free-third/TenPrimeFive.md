# Five positive inputs require a prime at least 31

Let $a<b$ be any two coefficients of a triple of distinct positive integers and let $c$ be its third coefficient. Suppose there are five distinct positive integers $x$ such that
$$
(1+ax)(1+bx)(1+cx)
$$
is a square. Then at least one of the ten reduced rational numbers
$$
z_x=\frac{a(1+bx)}{b-a},\qquad
1+z_x=\frac{b(1+ax)}{b-a}
$$
has a prime divisor at least $31$ in its numerator or denominator.

This holds for each choice of the two coefficients. All coefficient sizes, the position of $c$, and all five input heights are unrestricted. This theorem strengthens the earlier [six-input result](TenPrime.md).

## From the complete source to five-input configurations

Let $P=\{2,3,5,7,11,13,17,19,23,29\}$. If $z_x$ and $1+z_x$ are $P$-units, writing $z_x=v/u$ in lowest terms gives the positive primitive triple $u+v=w$, with $w/u=1+z_x$ and $u,v,w$ supported on $P$. Rafael von Känel and Benjamin Matschke supply the complete symmetry-normalized source of $20,015$ triples. Their pinned data, attribution, source hash and CC BY-NC terms are recorded in [TenPrime.md](TenPrime.md).

The exact divisor reduction in [EveryThirdCoefficient.md](EveryThirdCoefficient.md) gives the coprime first pair $(A,B)$ and the positive heights $h=\gamma x$, where $\gamma=\gcd(a,b)$, $a=\gamma A$ and $b=\gamma B$. Regenerating the complete source gives $5,180,569$ tested divisors, $92,999$ distinct first pairs and $138,366$ height rows. Precisely $2,738$ pairs have at least five heights.

For any five selected heights put
$$
g=\gcd(h_1,\ldots,h_5),\qquad
t_i=h_i/g,\qquad
d_i=\operatorname{sf}((1+Ah_i)(1+Bh_i)).
$$
An original third coefficient produces the positive integer $C=(g/\gamma)c$. Its necessary equations are
$$
1+t_iC=d_i y_i^2\quad(1\le i\le5).
$$
The reductions $C=gA$ and $C=gB$ correspond exactly to $c=a$ and $c=b$.

The complete simultaneous residue sieve enumerates $3,904$ possible gcd groups and tests $4,698,960$ branches. It rejects $4,414,084$ immediately, leaving precisely $91,551$ five-element subsets with their actual gcd.

## Complete solution of the surviving systems

Each row is assigned to the first applicable complete method.

| Method | Five-element subsets |
| --- | ---: |
| Three-height system already solved in the six-input theorem | 77,803 |
| Equal square classes in a pair of heights | 379 |
| Integral scaling of a previously solved three-height system | 383 |
| Additional complete three-height cover | 12,986 |
| **Total** | **91,551** |

For the second method, equality of $[r d_r]$ and $[s d_s]$ gives an integer $V$ with
$$
U=2rsC+r+s,\qquad V^2=4rs(1+rC)(1+sC),\qquad U^2-V^2=(r-s)^2.
$$
As $C,r,s>0$, the positive divisor pairs $(U-V,U+V)$ give every possibility. Each recovered $C$ is tested against the five original equations.

The third method has $63$ verified transfers. In every transfer, the three new heights equal $\alpha$ times the previous heights, with identical multipliers, and $\alpha\in\{2,3,4,5,8\}$. Therefore an integral solution $C$ for the new triple gives the old integral solution $\alpha C$. Retaining the old solutions divisible by $\alpha$ gives a complete list for testing all five equations.

The final method covers every remaining five-set by one of $2,519$ three-height systems with three distinct square classes $[t_i d_i]$. Each has three distinct nonsplit pair fields. The balanced generalized-Pell enumerator and the first-exponent sieve use the existing Matveev bound with the cubic-bound option disabled. The exact calculations enumerate $12,757$ generalized norm representatives and perform $53,349,699$ residue tests. The maximum used first-field continued-fraction period is $11,840$, the largest number of representatives in one system is $165$, and the maximum terminal lifting stage is $353$. [Exponent bound](../../../../projective-grids/SingleOrbitExponentBound.md) [Generalized norm cover](../../../../projective-grids/NineUnrestrictedFibers.md)

Every coefficient from these methods was tested in all five original equations. The resulting *complete positive* $C$-lists are as follows.

| Entire positive $C$-list | Five-element subsets |
| --- | ---: |
| $\{gA\}$ | 36,205 |
| $\{gB\}$ | 47,910 |
| Empty | 7,436 |
| **Total** | **91,551** |

Only repeated original coefficients survive, which proves the theorem for distinct coefficients.

## Source and replay

A second enumeration generated all ten-prime smooth integers through the published maximum $u+v=289,478,389,760$. It then checked $479,366,376$ coprime ordered candidates for the two larger entries of a primitive ABC triple. The resulting sorted $20,015$-row, $204,830$-byte source matched the author-derived archive with SHA256 49fa679a64af81a8179d199a9ed56f4f23b23b0485ce1247f756c130b87dc9ef. This independently reproduces the data through the author's maximum. The absence of further source rows above that maximum is the published completeness input. [Source cross-check](regenerate-ten-source.mjs)

The full checker regenerates all source pools, enumerates all locally viable five-sets, verifies every covering triple and scaling, and checks every final coefficient list. It replays both the $2,006$ inherited arithmetic receipts and all $2,519$ new ones in bounded-memory batches using the original production implementation. Run the checker without arguments for the full calculation, or use the projection-only option to reproduce the entire finite source-to-configuration classification from the archived arithmetic receipts. [verify-five.mjs](verify-five.mjs)

The complete mathematical computation and the source-to-final-table replay finished in V8. The new large-batch producer used an exactly bounded Number implementation of Euler's criterion and a cached fixed-cap prime table. The largest modular product is below $65,000^2<2^{53}$. Fifteen initial optimization controls matched complete original receipts. The final standalone verifier also compared twenty complete receipts spread across indices 0–2518 using the unmodified production arithmetic. The combined unmodified Node command-line replay remains pending while the native environment is offline.

The durable certificate consists of the original checkpoint, the following range, and the final results. The final file records the complete outcome and supersedes the earlier progress status. [Initial field results and full cover](five-input-extension.json) [Fields 575–824](five-input-ranges/fields-0575-0824.json) [Fields 825–2518 and complete verdict](five-input-final.json)
