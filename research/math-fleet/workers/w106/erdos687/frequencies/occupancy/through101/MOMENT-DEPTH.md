# How many occupancy moments certify the finite R5 inequality?

The [grouped R5 table](../../diagonal.csv) contains 158 tests through $X=101$. Exactly 27 satisfy $P_x E_X(X)<P_X$, where $E_X(X)$ counts empty starts in one $P_X$-period. For each passing test, the [certificates](moment-depth-certificates.json) give the **least degree $d$** for which the total period, the ceiling $0\le K\le H$, and the first $d$ binomial moments of the occupancy $K$ force the strict inequality. Here $H$ is the largest occupancy seen in the measured histogram, supplied to the moment method as an upper bound.

Thirteen cases can use fewer than $H$ moments. Fourteen need every moment through $H$. The largest saving is at $x=16,\ X=64$, where eight moments suffice with $H=16$. The nine passing rows added in the extension through 101 all save at least three moments. The table gives their exact minimum degrees.

| $x$ | $X=4x$ | Ceiling $H$ | Least degree $d$ | Orders saved |
| ---: | ---: | ---: | ---: | ---: |
| 17 | 68 | 17 | 12 | 5 |
| 18 | 72 | 18 | 12 | 6 |
| 19 | 76 | 18 | 15 | 3 |
| 20 | 80 | 19 | 15 | 4 |
| 21 | 84 | 20 | 15 | 5 |
| 22 | 88 | 21 | 14 | 7 |
| 23 | 92 | 22 | 18 | 4 |
| 24 | 96 | 23 | 18 | 5 |
| 25 | 100 | 23 | 18 | 5 |

Each upper certificate is a polynomial whose expectation uses only the stated moment orders. Each lower certificate is a nonnegative **integer** histogram with exactly $P_X$ starts. It matches the true moments through $d-1$ and attains at least $P_X/P_x$ empty starts. Therefore one fewer moment cannot force the strict inequality even when the phase counts must be integers. For all nine rows above the alternative histograms also put positive mass at $H$. At the other 131 rows the actual primorial histogram already violates the strict test.

These are limits on the information in a support bound and a specified list of moments. The alternative histograms obey those constraints. Additional congruence information about where individual units can occur could give a stronger sieve bound. The eventual R5 estimate for every fixed $k$ remains open.

## Checking sufficiency and necessity

Let $A_k$ be the observed number of starts with $k$ units and $B_j=\sum_k\binom kj A_k$ its unnormalized binomial moments. A polynomial $Q$ of degree at most $d$ satisfying $Q(0)=1$ and $Q(k)\ge0$ at the integers $1,\ldots,H$ gives
$$
 A_0\le\sum_k A_k Q(k)=\sum_{j=0}^d (\Delta^j Q)(0)B_j .
$$
Here $\Delta Q(k)=Q(k+1)-Q(k)$ is the forward difference. When the right-hand side is smaller than the integer threshold $P_X/P_x$, the first $d$ moments certify the R5 test. The verifier computes this upper bound by forward differences and checks every lattice value for nonnegativity.

For example, at both $x=17$ and $x=18$ the degree-12 polynomial
$$
 Q(k)=\prod_{r\in\{3,4,6,7,8,9,10,11,12,13,14,15\}}(1-k/r)
$$
works. Its unnormalized expectations are approximately $0.724$ and $0.467$ times the respective thresholds. The integer alternatives in the certificate file have the same first eleven binomial moments as the true laws but enough empty starts to reach the thresholds. The verifier checks the moments, period, and empty count of every alternative directly using integers.

## Finding the polynomials

Optimizing an empty-bin or union-probability bound over specified binomial moments is a classical finite discrete moment problem. Prékopa treated the linear-programming formulation and sharp Boole–Bonferroni bounds. [Prékopa, *Operations Research* 36 (1988), 145–162](https://doi.org/10.1287/opre.36.1.145)

For $0\le d\le H$, a minimizing polynomial may be taken to have $d$ distinct roots in $\{1,\ldots,H\}$. To see this, fix $Q(0)=1$. If fewer than $d$ positive lattice constraints are tight, choose a nonzero polynomial of degree at most $d$ vanishing at zero and at all current roots. Orient it so its expectation is nonpositive and it is negative at some remaining lattice point. When the expectation can be made strictly negative, such a point exists because the observed weights are nonnegative. When the expectation is zero, either orientation has the same cost. Move along this direction until one more constraint becomes tight. Iteration reduces the search to finitely many root sets without increasing the objective.

At such a vertex the polynomial is $\prod_r(1-k/r)$. Its first and second roots must be consecutive integers, as must each subsequent pair, since the sign is negative between the roots of each pair. In odd degree the final root must be $H$. Conversely every such collection of disjoint adjacent pairs, with that final root in odd degree, gives a feasible polynomial.

The real-probability extremizer has an explicit certificate. Let $t_0=0,t_1,\ldots,t_d$ be the minimizing nodes and let $\ell_i$ be their cardinal Lagrange polynomials. With $L(f)=\sum_k A_k f(k)$, set $w_i=L(\ell_i)$. For $i>0$, adding a sufficiently small positive multiple of $\ell_i$ to the minimizing polynomial keeps all constraints valid and so $w_i\ge0$. At node zero, $\ell_0$ is the minimizing polynomial itself and $w_0\ge0$. Interpolation gives $L(f)=\sum_i w_if(t_i)$ for every polynomial through degree $d$. Thus the weights have the given moments and attain the upper bound. They may be fractional. For the lower degree in each of the 27 actual tests, the stored integral alternative gives the stronger fixed-period witness.

## Reproduction

Run the verifier from this directory. It reads both occupancy tables and the grouped R5 table, recomputes the moments, checks the upper polynomial from its roots, and verifies the competing integer histogram for every passing row. The search flag enumerates the adjacent-root polynomials and regenerates the certificate file using exact integers and fractions. An independent exact rational simplex calculation gave the same minimum degrees in all 27 cases. [Verifier and generator](moment_depth.py)

~~~sh
python3 -I moment_depth.py
python3 -I moment_depth.py --regenerate | cmp - moment-depth-certificates.json
~~~

The [asymptotic moment-order obstruction](../../../amplification/MOMENT-ORDER-BARRIER.md) gives a lower bound growing with $x$ for every fixed R5 exponent parameter. It includes explicit integral phase transfers and examples beyond the measured histograms.
