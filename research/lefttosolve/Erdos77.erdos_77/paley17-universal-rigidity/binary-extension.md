# All rank-at-most-eleven Paley diagonals over arbitrary binary fields

Let A be the ordinary zero-diagonal adjacency of the Paley graph on seventeen vertices. Its nonzero square differences modulo seventeen are 1, 2, 4, 8, 9, 13, 15, 16. For every field $K$ of characteristic two, a matrix $A+\operatorname{diag}(d)$ has rank at most eleven precisely in the following two disjoint cases.

* At most three entries of $d$ differ from zero. If the number of these entries is $s$, the rank is $8+s$.
* At most two entries of $d$ differ from one. If the number of these entries is $s$, the rank is $9+s$.

For a finite field of size $q$, the census polynomial by rank is
$$
z^8\sum_{s=0}^3 {17\choose s}(q-1)^s z^s+
z^9\sum_{s=0}^2 {17\choose s}(q-1)^s z^s .
$$
For instance, over the two-element field there are respectively 1, 18, 153 and 816 diagonals of ranks eight through eleven. The argument permits exceptional entries outside the prime subfield.

## A seven-coordinate test over the prime subfield

Take $W=(0,1,2,3,4,5,6)$. For each unordered partition of its ten-vertex complement into five sites $I$ and five sites $J$, use the minor with rows $W,I$ and columns $W,J$. The resulting 126 multiaffine polynomials depend only on the diagonal entries on $W$. The factor for corner $T\subset W$ in their interpolation formula is
$$
b_T(d)=\prod_{i\in T}d_i\prod_{i\in W\setminus T}(1-d_i).
$$
Indeed the $b_T$ form the basis dual to evaluation on the Boolean corners, in any characteristic.

At binary corners of weight at most three, extend the tuple by zeros. The full matrix has rank at most $8+3$. At corners of weight at least five, extend by ones and use rank at most $9+2$. Both base ranks follow directly by binary elimination. Each of the 126 minor polynomials therefore vanishes on every corner outside weight four. On the 35 weight-four corners its values form one row of a binary matrix. Elimination gives rank 34, with the unique nonzero binary null word supported on the masks
$$
29,43,45,83,90,92,101,106.
$$
Bit zero denotes the first vertex. The executable certificate computes the full 126 by 128 table directly as determinants of the indicated binary submatrices.

For a rank-at-most-eleven tuple over $K$, all the minor values vanish, so the vector of the 35 values $b_T(d)$ lies in the scalar extension of this one-dimensional kernel. Any nonzero such vector has support of size eight. Its actual nonzero support consists precisely of all four-sets containing the sites with $d_i=1$ and disjoint from the sites with $d_i=0$. If there are $h$ sites where $d_i\notin\{0,1\}$, the nonempty support therefore has size ${h\choose j}$ for some $0\le j\le h\le7$. None of these binomial coefficients is eight. Thus every weight-four $b_T(d)$ is zero.

Across all weights, the nonzero $b_T(d)$ are exactly the Boolean interval from the set of forced ones to the complement of the forced zeros. Its set of weights is an interval of integers missing four, so either there are at least four actual zero entries or at least five actual one entries on the window. Two successive translates share six sites. Different window types would force at least three zeros and four ones in that common six-set. Consequently all seventeen windows have the same type. Every site is counted seven times, so the total number of exceptions is at most seven in the zero case or at most four in the one case.

## Eliminating the excess exception counts

For either binary base $B=A+\eta I$, with rank $b$, let $s$ be the number of diagonal changes, let $S$ be their support and let $k$ be the rank of the evaluation map $\ker B\longrightarrow K^S$. Choose a column-space basis $H$ for $B$. Symmetry gives $B=HCH^T$ with a nonsingular $b\times b$ matrix $C$. Indeed for a left inverse $L$ of $H$ take $C=LBL^T$. The matrix $X=[H\mid I_S]$ has rank $b+k$, by restriction to the annihilator of the columns of $H$. The perturbed matrix is $X\,\mathrm{diag}(C,D_S)X^T$ with $D_S$ diagonal and invertible. Sylvester's rank inequality gives the lower bound $b+2k-s$, and rank subadditivity gives the upper bound $b+s$.

The relevant kernel-coordinate ranks are binary and unchanged by extension of scalars. Exhaustion of the indicated subsets gives the following minima. For example, among the six-site subsets at the zero center, 68 have projection rank five and 12,308 have rank six.

| Center | Base rank | Number of changed sites | Minimum projection rank |
|---|---:|---|---|
| 0 | 8 | 1, 2, 3, 4, 5, 6, 7 | 1, 2, 3, 4, 5, 5, 6 |
| 1 | 9 | 1, 2, 3, 4 | 1, 2, 3, 4 |

For $s\le3$ at zero and $s\le2$ at one the bounds agree. At every excess exception count permitted by the window argument the lower bound is at least twelve. This proves the classification.

Run `node verify-binary-extension.js` in this directory and compare stdout byte for byte with `binary-extension.json`. The script checks all 16,128 window evaluations, every listed projection rank, and the actual complete rank at all 131,072 binary diagonals. The local Node run exited zero. Source SHA-256 is `accedfebba21ec26a700e6ac8d650794915253992b3a1a6369dc4c9f707e5ae9` and stdout SHA-256 is `8e8e7690820d9a64589d69fdb980e9168b17037e97f833ea1da4516c8485622b`.
