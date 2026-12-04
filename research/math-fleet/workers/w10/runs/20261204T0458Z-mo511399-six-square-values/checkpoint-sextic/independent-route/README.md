# An interpolating cubic through six prescribed square values

For six distinct positive integers $x_i$, write $s_j$ for their elementary symmetric functions, $P=s_6$, and $D=4s_2-s_1^2$. Set

$$
 J(X)=X^3-s_1 X^2/2+DX/8,\qquad G(X)=(J(X)+v)^2-\prod_i(X-x_i).
$$

The degree falls to at most three. Each $G(x_i)$ is a rational square. To arrange a root at $-1/a$, a positive integer $a$, we need an integer $S$ with $S^2=\prod_i(ax_i+1)$. This condition enumerates exactly by sorting triples by their squarefree product and pairing matching triples, keeping the first three indices below the last three. Then

$$
 V=8a^3v=\pm 8S+8+4as_1+a^2D,\qquad K^2=64a^6G(0)=V^2-64a^6P.
$$

With positive square $K^2$, the normalized polynomial $G(X)/G(0)$ has constant 1 and all six marked values remain rational squares. If $B_i$ denotes its coefficient of $X^i$, then $b+c=B_1-a$ and $bc=B_3/a$. We check integrality, the quadratic discriminant, strict ordering and all six square products by GMP. The native run took 11.72 seconds for $1\le a\le96$ and $1\le x_1<\cdots<x_6\le180$. It found 34,987,838 qualifying sextuples counted with their anchoring $a$, 69,975,676 signed sections, and 333,246 positive square normalizations. Twenty-two survived the integer sum/product and necessary ordering filters. None yielded allowed $b,c$. A separate brute-force Fraction polynomial oracle matched all intermediate counters for $a\le4,\ x_i\le20$, including 97 positive square normalizations.

A second search drops the condition on $G(0)$. It retains each nonsingular cubic with three distinct rational roots. For each choice of one of the four rational branch points as the coordinate pole, and either orientation, a positive affine normalization must put all six marked coordinates above the largest transformed root. Let $e=\min r_j,\ R=\max r_j$ and $g=\gcd_{\mathbb Q}(z_i-e)$. Necessarily $g>R-e$, since $z_i-e=(q-e)(1+a_e y_i)$ for positive integral transformed coefficients and positive integral marked inputs. Candidate origins are exactly among $q=e+g/h, 1\le h<g/(R-e)$. The least positive rational common multiple of $q-r_j$ suffices as the coordinate scale. Direct square tests guard every reported model. The recorded run on $1\le a\le15,\ 1\le x_i\le55$ produced 2,060 nonsingular full-split sections. Among 13,624 charts preserving all six finite points, 204 put all six above the roots. None passed the necessary common-divisor bound. An independent expanded-polynomial and earlier clique-code calculation matched all seven counters on $a\le3,\ x_i\le30$, including 138 full-split sections and four all-exterior charts.

The input sets are finite. Each construction selects marked squares lying on one cubic graph, which is an additional condition on six candidate points. The finite results leave the unrestricted MathOverflow problem open.

## Reproduction

Run these commands in the checkpoint directory with a C++17 compiler, GMP, and Python 3.

```sh
g++ -O3 -std=c++17 mestre_join.cpp -lgmpxx -lgmp -o mestre-join
python mestre_oracle.py ./mestre-join
python mestre_projective_oracle.py ./mestre-join
./mestre-join 180 1 96
./mestre-join 55 1 15 rebase
```
