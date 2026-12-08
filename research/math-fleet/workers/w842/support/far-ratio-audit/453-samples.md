# Independent three-row audit of the 453m bound

The positive subset enumeration agrees with the canonical checker on all sixteen integer role coefficients for each of the requested support sizes. The ordinary four-role cyclic convolution and exact rational budget give the following strict margins, rounded down to millionths.

| Support size | Minimum order | Selected positions | Total slots | Margin in millionths |
| --- | --- | --- | --- | --- |
| 86 | 444 | 43 | 2738 | 21812940 |
| 360 | 1902 | 180 | 11486 | 155526 |
| 362 | 1913 | 181 | 11552 | 86276 |

For a single role write $A_d(X)=(1+X)^d-1$. Choose $i$ of the $q-74$ six-slot labels and $j$ of the 74 seven-slot labels. For each choice, the number of ways to select $r$ slots is $[X^r]A_6^i A_7^j$. The program builds the powers by positive polynomial multiplication, extracts the coefficient by a dot product, and multiplies by the two binomial label-choice counts. Summing over $i+j=k$ gives the exact number $C_k$ with precisely $k$ occupied labels. As an independent normalization check, $\sum_k C_k={6q+74\choose r}$.

With the weight $P/Q$ in lowest terms, the integer for residue $s$ is
\[
 r!\sum_{k\equiv s\pmod {16}} C_kP^kQ^{r-k}.
\]
The independent code compares every integer against the immutable reference, squares the cyclic vector twice, restores the weight and binomial normalizations, and checks the resulting margin. The three complete sixteen-entry vectors are retained as decimal strings in `samples-453.json`. The in-process V8 comparison was executed on 2026-12-08 UTC.

To replay, supply the original `far476.mjs` file at commit `db33dd0e5c6f953d482e966306d53b0c16397423` and run `node check-453-samples.mjs /path/to/far476.mjs`. The driver first authenticates Git blob `8c54a856e1b26fe737f0cb95d02aee8e7dfea5c1` and uses its original profile for the reference comparison. The published [453m certificate](https://github.com/tharunekam/math-work/blob/db33dd0e5c6f953d482e966306d53b0c16397423/research/math-fleet/workers/w842/support/affine-kernel-20261208/far-ratio/far476.mjs) records the 277-row calculation.
