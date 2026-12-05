# Limiting derivative spectrum of every fixed-index cubic Gold twist

Keep the permutation hypotheses and notation of the [exact-ten theorem](EXACT-TEN.md). For any fixed Gold index $s$ and any admissible cubic-character orientation, the number of outputs of a nonzero derivative with exactly $2j$ inputs is
$$
p_j S+O_s(\sqrt S),\qquad 0\le j\le5.
$$
The same formula holds for the reciprocal permutation: for a monomial, exchanging graph coordinates identifies nonzero input/output differences, and rescaling shows that their common multiplicity distribution is preserved. More explicitly the values on nonzero outputs $b$ of the inverse at increment one correspond bijectively to those at $b^{-d}$ of the original at increment one, for the original unit exponent $d$. The zero output has no preimages in either permutation.

| Inputs in the fiber | Limiting fraction of outputs |
| ---: | ---: |
| 0 | $11648/19683$ |
| 2 | $6416/19683$ |
| 4 | $1442/19683$ |
| 6 | $667/78732$ |
| 8 | $10/19683$ |
| 10 | $1/78732$ |

Here $S=2^n$ tends to infinity through degrees with $\gcd(s,n)=2$ for which the twist is a permutation. The error constant is uniform between the two orientations. In particular one in $78{,}732$ outputs asymptotically has ten inputs.

## Nonzero relative trace

Fix $\lambda\in\mathbb F_4^\times$ and parametrize the outputs of relative trace $\lambda$ by $b=\lambda(X^D+X+1)$. The trace map has equally sized fibers, and each such $b$ comes from exactly four values of $X$. These are the only possible pure inputs. The two candidate unordered pure pairs are $X,X+1$ and $X+\omega,X+\omega^2$. The first pair is realized precisely when its two entries have color $\lambda$, and likewise for the second.

For each $\nu\in\mathbb F_4^\times$, the unique possible oriented mixed pair has $Z_\nu^c=1+b/\nu$. It is realized precisely when $Z_\nu+\omega^2,Z_\nu+\omega$ have colors $\nu\omega,\nu\omega^2$. Apart from the fixed finite set of branch values and the endpoint exception, these five binary tests account for every possible pair.

The ten raw color coordinates are equidistributed over $\mu_3^{10}$ up to $O_s(\sqrt S)$ in their counts over $X\in F$. Indeed for **each** of the $3^{10}$ prescribed assignments the [geometric-rank proof](EXACT-TEN.md) gives a connected constant twist of the same genus. The factor $\lambda$ in $b$ only permutes the labels of the three auxiliary equations. Each successful $X$ contributes exactly $3^{10}$ rational lifts, since its three $Z$ coordinates are uniquely determined in the field and each nonzero cube has three roots. Hasse–Weil bounds above and below give $S/3^{10}+O_s(\sqrt S)$ successful values for each assignment. The constants and discarded boundary are uniform in the assignment.

Under uniform independent raw colors, the five tests use disjoint coordinate pairs, with success probability $1/9$ each. Hence the number of realized pairs has the binomial law with parameters $5,1/9$. Counting across all assignments and dividing by the exactly four $X$ values of each $b$ proves the claimed asymptotic conditional on this trace sector.

## Zero relative trace

Parametrize by $b=X^D+X$, four-to-one. No pure pair can have such an output. For the three mixed pairs keep the same equations and the six associated color functions. Over the $X$-line the degree-$c^3$ Kummer cover still has three disjoint simple branch sets of size $D$ and a pole at infinity. The six mixed functions are independent modulo cubes by choosing a private zero for each: at $Z_\nu=e$ the coordinate $Z_{\nu e}$ is zero, the third coordinate can avoid its forbidden values, and the valuation of the targeted factor is $c$, coprime to three. The same constant-twist count now gives $S/3^6+O_s(\sqrt S)$ for every six-color assignment. This sector therefore has the binomial law with parameters $3,1/9$.

There are three nonzero trace sectors and one zero sector, of the same size. Consequently $p_j$ is the $j$th probability in the mixture of the first law with weight $3/4$ and the second with weight $1/4$. The values in the table sum to one and their mean number of inputs is one, as required by a derivative on a field of size $S$. [Enumeration of all color assignments](check-spectrum-law.py) · [Exact rational replay](spectrum-law-replay.txt)
