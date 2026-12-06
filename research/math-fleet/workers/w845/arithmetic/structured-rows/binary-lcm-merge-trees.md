# Binary merging of signed rows in the nine-factor problem

For a positive weight $a$, a signed row is $F(X^a)$ for a power series $F$ with all integer coefficients in $\{1,-1\}$. Multiplying a row by its constant normalizes that constant to $1$ and preserves flatness. The original nine factors differ from the zero-indexed product by $X^9$.

## Construction

For weights $a,b$ put $L=\operatorname{lcm}(a,b)$. Choose normalized Littlewood polynomials $A,B$ with respectively $L/a,L/b$ coefficients. For any normalized signed row $D$, take the two factors

$$
\frac{A(X^a)}{1-X^L},\qquad B(X^b)(1-X^L)D(X^{2L}).
$$

In the first row the block repeats. In the second row each coefficient of $D$ chooses a block and its negative, in succession. Disjoint block supports give a sign at every index of both rows. Their product equals $A(X^a)B(X^b)D(X^{2L})$.

Use this identity at each vertex of an unordered labelled full binary tree on $1,\ldots,9$, assigning the weight $2L$ to its parent. The product obtained is $Q(X)D(X^W)$. Each merge adds $2L-a-b$ to the polynomial degree, so $\deg Q=W-45$. Consequently the product is flat exactly when $Q$ is flat, independently of $D$. Choosing $D=1/(1-X)$ would give a periodic solution. This is a special case of the public periodic-certificate approach attributed to Namedx2. The restriction investigated here is the binary LCM block construction.

## Exhaustive obstructions

Every tree of final weight $W=10080$ fails. Independently of final weight, every tree with at most 140 free signs in its normalized blocks fails. For the first statement, successive mod-four tests give the following counts.

| Last degree tested | Trees tested | Trees remaining |
|---:|---:|---:|
| 225 | 18,765 | 3,945 |
| 600 | 3,945 | 835 |
| 1,400 | 835 | 334 |
| 2,800 | 334 | 139 |
| 5,300 | 139 | 0 |

The latest contradiction is at degree 5,043. The bounded-cost calculation includes 15,949 trees, or 12,628 distinct full factor profiles, with final weights 10,080, 20,160 and 40,320. Degree 120 leaves 412 trees. Degree 199 eliminates the last one.

For each subset of labels, partition it into two unordered nonempty submasks exactly once. Combine their weights and factor multisets, adding $L/a-1+L/b-1$ to the free-sign count. All weights divide their ancestors, and costs are nondecreasing. At cutoff $N$, two multisets with the same visible weights and block lengths clipped to $1+\lfloor N/w\rfloor$ have identical coefficient conditions through $N$. Retain tree multiplicities when merging these profiles. Computing finer profiles at every cutoff distinguishes trees that agreed at earlier cutoffs. Across all final weights there are $15!!=2{,}027{,}025$ labelled trees. The smallest final weight is 10,080. The unique minimum-cost tree has 79 bits:

$$
(((3,7),8),((4,(1,5)),((2,6),9))).
$$

Two independent exact prefix searches, direct convolution and logarithmic differentiation, reproduced 14 normalized assignments through degree 21 and none through 22. The prefix normalization uses $X\mapsto-X$ to make the degree-one coefficient positive.

## Checking a linear contradiction

Write the block factors as $S_i-2B_i$, where $S_i$ is the all-positive block and the coefficient of $X^{jw_i}$ in $B_i$ is the unknown sign bit $b_{ij}$ for $1\le j<\ell_i$. Put $H=\prod_i S_i$. If $H_n$ is even, flatness requires $Q_n=0$. Products of two bit terms vanish modulo four. Dividing the coefficient by two gives the equation over $\mathbb F_2$

$$
\sum_{i,j} [X^{n-jw_i}]\prod_{h\ne i} S_h\, b_{ij} = H_n/2 \pmod 2.
$$

A certificate consists solely of even-parity degrees for which the XOR of the left sides is zero and the XOR of the right sides is one. The linear solver records degrees during elimination. An independent verifier multiplies every complementary block product and checks each sign column by bitset intersection. For the 79-bit tree one such degree set is 2, 21, 24, 28, 29, 30, 32, 33, 34, 37, 38, 39, 40, 41, 43, 51, 54.

Run **node tree-replay.js** beside **tree-profiles.js**, **tree-bounded-cost.js**, **tree-mod4-linear.js**, and **tree-mod4-verify.js**. The script regenerates each contradiction and verifies it independently. The larger final weights with more than 140 signs and the unrestricted nine-row question remain open in this calculation.
