# Three supported inputs on 78 small coefficient pairs

Let $P$ be the primes through $47$. Take coprime integers $1\le a<b\le16$, other than $(1,2)$, and write $F_c(x)=(1+ax)(1+bx)(1+cx)$. A positive integer $x$ is supported if all prime factors of $(1+ax)(1+bx)$ belong to $P$. For each pair let $u$ be the smallest supported positive integer for which $1+au$ and $1+bu$ are both nonsquares.

Suppose $c$ is a positive integer distinct from $a,b$. Assume that $F_c$ is a square at $u$ and at two other distinct supported positive inputs, and that $47$ divides $(1+ax)(1+bx)$ for at least one of those two other inputs. The following table gives every possibility. Its input lists include all positive integers at which $F_c$ is square.

| Coefficients $(a,b,c)$ | All positive inputs | Positive square roots |
|---|---|---|
| $(2,5,287)$ | 1, 24, 28 | 72, 6391, 8037 |
| $(3,5,4658)$ | 2, 16, 310 | 847, 17199, 1443981 |
| $(5,6,5081)$ | 1, 24, 169 | 462, 46255, 858690 |

The unrestricted fixed-curve determinations appear in [Three positive small-pair fibers](ThreePositiveSmallPairFibers.md). The present certificate proves exhaustion of the coefficient choices, including $c$ below $b$, at every coefficient and input height. In particular, a six-input chart with any one of the 78 coefficient pairs cannot satisfy these three input conditions.

## Source and finite reduction

For each supported $x$, the reduced rational number $v/w=a(1+bx)/(b-a)$ gives a primitive $P$-unit triple with summands $w,v$ and sum $w+v$. The other unit is $1+v/w=b(1+ax)/(b-a)$. Conversely, both factors $1+ax,1+bx$ are supported for any positive integral $x$ obtained from such a ratio because $a,b,b-a$ are themselves supported. The reduced denominator $w$ divides $b-a$. The verifier tries both orientations of every author row and restores the input by
$$
x=\frac{v(b-a)/w-a}{ab}.
$$

Rafael von Känel and Benjamin Matschke provide the complete positive table of 839,638 primitive rows. Its provenance, authorship and CC BY-NC 3.0 license are documented with [the original reduction](FifteenPrimeAnchor.md). The source commit is `97034f286c52b8e64f82bf00816a561aa01e26cd`; the source file has Git blob `535aa15dc5a0d7c32c5d2adbb62d920546fb7357`. We extracted all 24,391 rows whose smaller summand is at most 63, sufficient for every denominator here. The accompanying two-column file contains the two summands in author order. Its 209,360 bytes have Git blob `539d350625603d7a8534904a903abac8a366059c`. The original data license applies to this projection.

This gives 17,405 supported heights across the 78 pairs. The largest is 1,008,633,384,659. The chosen anchor $u$ equals 1 on 52 pairs, 2 on 24 pairs and 3 on two pairs. None of these anchor products contains 47. Of 1,271,141 eligible triples, 712 pass simultaneous modular tests at 23 moduli.

## Integral coefficient recovery

Write $d_i$ for the squarefree part of $(1+ax_i)(1+bx_i)$. The exact conditions are $1+cx_i=d_i y_i^2$. Divide all three heights by their common gcd $g$ and solve for $C=gc$. The [unanchored proof](UnanchoredFiveAndSix.md) gives the split divisor identity and effective three-field method. Eight of the 712 systems split and the other 704 close via the unbounded Pell exponent sieve. Their certificates record 6,200 starting representatives and 159,004 lifting tests. After checking all three equations, $g\mid C$ and distinctness of $c=C/g$ from $a,b$, exactly the three models above remain.

Run `node verify-complete-small-pairs.mjs` for the entire replay. Optional integer arguments select a half-open interval of the 712 field computations. To regenerate the source projection, run `python3 extract-small-summands.py AUTHOR_FILE author-rows-small-summand.txt`. A complete second arithmetic run in V8 reproduced all 712 outputs using the original unmodified field solver. The Node command-line wrapper and Python utility await native execution.
