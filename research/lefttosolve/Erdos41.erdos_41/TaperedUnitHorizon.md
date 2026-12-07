# A rank 75,000 obstruction for the unit cubic deadlines

Every strictly increasing ordinary B₃ row of 75,000 nonnegative integers has a rank $i$ with $a_i>i^3$, with ranks starting at one. This finite certificate improves the 80,000-rank instance in [AdaptiveUnitHorizon.md](AdaptiveUnitHorizon.md). The arbitrary-multiplier question in Erdős problem 41 remains open.

## Autocorrelation of unequal smoothing weights

Partition the integer shifts $1,\ldots,Pm$ into consecutive blocks of width $m$. Give block $j$ positive integer weight $w_j$ in decreasing order, and divide by $T=mS$, where $S=\sum_jw_j$. Write $q$ for this probability mass function and $K(d)=\sum_t q(t)q(t+d)$. Define $c_j=\sum_i w_iw_{i+j}$, extending the sequence by zero. For $1\le k\le P$ put

$$
\theta_k=\frac{k^2(c_{k-1}-2c_k+c_{k+1})}{S^2},\qquad K_\ell(d)=\frac{(\ell-|d|)_+}{\ell^2}.
$$

Then $K=\sum_k\theta_k K_{km}$. At $d=jm$, the identity reduces to $\sum_{k>j}(k-j)(c_{k-1}-2c_k+c_{k+1})=c_j$. Between successive multiples of $m$, the overlap counts interpolate linearly, since shifting by one site transfers one site at each block boundary. Symmetry gives the identity at negative lags. Both sides vanish for $|d|\ge Pm$. The application checks every $\theta_k\ge0$, and $\sum_k\theta_k=1$ follows by summing the kernels.

Here $w=(12,8,5,3)$, $m=27,648,000$ and $T=774,144,000$. The four mixture numerators over 784 are 24, 76, 108 and 576. The zero-lag mass is $K(0)=121/10838016000$.

## Upper and lower energies

Use the symmetric nonnegative pair weights and vertex charges of the [earlier integer checker](verify_adaptive_unit_horizon.js), satisfying $2v_{ij}^2\le\lambda_i+\lambda_j$. Put $V(t)=\sum_{ij}v_{ij}q(t-a_i-a_j)$ and $E=\sum_t V(t)^2$. Write $L=\sum_i\lambda_i$, $R=\max_i\sum_jv_{ij}^2$, $Z=\sum_{ij}v_{ij}^2$, and $D$ for the signed nonzero site differences. As in the earlier proof, a nonzero primitive discrepancy contributes at most $2L$ and a genuine site difference contributes at most $4R$. Pair sums are unique up to permutation since the ordinary B₃ property implies B₂. This gives the exact zero-discrepancy coefficient $C_0=2Z-\sum_i v_{ii}^2$. Consequently

$$
 E\le 2L+(C_0-2L)K(0)+(4R-2L)_+\sum_{d\in D}K(d).
$$

The old-gap dual from [the earlier proof](AdaptiveUnitHorizon.md) applies independently at lengths $km$, using 247, 310, 355 and 391 anchors. A second pass checks every bucket inequality against every anchor offset and recomputes the total and duplicate allowance from the completed dual. Combining the four bounds with their nonnegative mixture coefficients gives $\sum_{d\in D}K(d)\le 29885678286931073/7491236659200000000$.

If $a_i\le i^3$ for every rank, a pair in rank blocks ending at $r,s$ has sum at most $b=r^3+s^3$. For the lower bound, place the shifted smoothing distribution at each model sum $b$. Its unnormalized masses are a sum of uniform indicators on the initial intervals of lengths $km$, with heights $w_k-w_{k+1}$ and $w_{P+1}=0$. The checker counts the exact overlap with each physical bucket. Merging adjacent buckets whenever their densities increase gives a nonnegative decreasing test $g$. If the final masses and widths are $M_j,W_j$, choose $g=M_j/W_j$ on pool $j$. Monotonicity gives $T\sum_t V(t)g(t)\ge\sum_j M_j^2/W_j$, and Cauchy–Schwarz yields $T^2 E\ge\sum_j\lfloor M_j^2/W_j\rfloor$.

## Integer comparison and reproduction

Run `node verify_tapered_unit_horizon.js` in this directory. The [machine-readable result](receipts/tapered-unit-rank75000.json) includes all four dual bounds, denominator normalization, squared-weight statistics and allocated mass. The run accounts for 5,625,000,000 ordered rank pairs in 5,890 rank blocks, 18,631 physical buckets and 5,352 final pools. It gives

$$
  T^2E\ge 26796299169214732674191779830286901990,\qquad
  E\le\frac{1046225364678068036888334342661830721}{23410114560000000}.
$$

The lower integer exceeds $T^2$ times the upper rational by more than 482 parts per million of the latter, contradicting the common deadline. The driver also compares the triangular decomposition with direct discrete convolution for three profiles and three block widths at every lag. This is an exact integer computation with a mathematical reduction. A Lean proof connecting this 75,000-rank statement to the upstream predicate remains outstanding.
