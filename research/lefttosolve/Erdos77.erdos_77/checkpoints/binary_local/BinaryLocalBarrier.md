# Binary graph obstruction to controlling diagonal Ramsey growth from local bounds

The comparison array below satisfies the Erdős–Szekeres recursion and admits finite graph witnesses for all diagonal degree and two-vertex common-neighbor bounds. Its diagonal has two different normalized exponential growth rates. An explicit mono-chromatic triangle violates the next, three-vertex common-neighbor bound on one of the same subsequences.

## The two scales

Let `a = 4^j`. For each nonnegative integer `n`, define `f(n)` to be the maximum of the integer part of `2n/3` and all the quantities `min(max(n − 3·4^j, 0), 9·4^j)` for `j ≤ n`. Put `q(n) = 2^f(n)`. The exponent is nondecreasing and increases by at most one at each step. It lies between the integer parts of `2n/3` and `3n/4`.

At `n = 6a` the exponent is exactly `4a`. At `n = 12a` it is exactly `9a`. Thus the normalized roots at those two indices are exactly `2^(2/3)` and `2^(3/4)`. The following stronger identities are kernel-checked as natural number equalities.

```text
q(12a)            = q(6a)^2 · 2^a
q(24a) · 2^(2a)  = q(12a)^2
```

The logarithmic error in squaring is proportional to the index on two successive doublings. Convergence of the normalized root for the actual diagonal Ramsey numbers would make that error sublinear.

## The bivariate capacities and graph witnesses

For positive `i ≤ j`, set `cap(1,j)=1`. For `i ≥ 2`, set `cap(i,j)=max(j,min(q(i)+h(i),q(j)))`, where `h(2)=0` and `h(i)=2` for `i≥3`. Extend by symmetry. The array is monotone in each argument, has `cap(2,j)=j`, agrees with `q` on the diagonal from index 2, and satisfies the two-predecessor Erdős–Szekeres upper recursion.

At each diagonal index `k≥5`, color the complete graph on the nonzero binary vectors of dimension `f(k)`. Two distinct vectors have red edge when their mod-two dot product is one and blue edge when it is zero. Write `q=q(k)`. Distinct nonzero binary masks give independent linear forms, so all four fibers of a pair of forms have size exactly `q/4` in the full cube. Removing the origin and endpoints gives the following statements for the actual loopless graph.

- The graph has exactly `cap(k,k)−1` vertices.
- Every red degree and every blue degree is at most `cap(k−1,k)−1`.
- For any two distinct vertices, every red/red, red/blue, blue/red, or blue/blue common-neighbor count is at most `cap(k−2,k)−1`.

These capacities belong to the comparison array. The global Ramsey avoidance condition imposes additional restrictions. Indeed, in even dimension `2t`, duplicating every coordinate embeds a blue clique of order `2^t−1` into this coloring. The array is a model of the listed upper bounds and local tests. The small diagonal value `cap(3,3)=4` illustrates the distinction from the sequence of exact Ramsey numbers.

## Where the third pin detects the obstruction

In dimension `m+4`, take the vectors with leading blocks `1100`, `0011`, and `1111` and with zero suffixes. They form a blue triangle. Their common blue neighbors have equal first and second bits, equal third and fourth bits, and a nonzero suffix. Their count is exactly `4(2^m−1)=q/4−4`.

At every `k=12·4^j`, the exponent three indices earlier is exactly `f(k)−3`. Thus `cap(k−3,k)≤q/8+2`, and this actual triangle has more than `cap(k−3,k)−1` common blue neighbors. The one- and two-vertex tests pass at that very index. For `k=12`, the graph has 511 vertices, the counted triangle has 124 common blue neighbors, and the comparison array's three-pin bound is 65.

The exceptional triples are sparse. For any three distinct nonzero binary masks `u,v,w` with `w ≠ u+v`, all eight joint-value fibers have size exactly `q/8`. Consequently an ordered pair `u,v` has at most one possible third vertex with an overfull common neighborhood, across all eight choices of colors. From dimension six on, the converse holds with exact color conditions: a triple overloads exactly when `w=u+v` and its three bits have even parity. Four of the eight patterns overload on each additive line. In the 511-vertex graph, 5,355 of 22,108,415 unordered triples are blue triangles with an overfull blue common neighborhood.

## The square-root cost of quadratic switching

In even dimension $2t$, change the color of an edge $uv$ by adding $Q(u)+Q(v)$ modulo two, with $Q(x)=x_1x_2+\cdots+x_{2t-1}x_{2t}$. Write $q=2^{2t}$. The signed sum of this quadratic function against any binary linear character is exactly $+\sqrt q$ or $-\sqrt q$. For three distinct vertices, each of the eight joint color classes has at most $q/8+\sqrt q/2$ common neighbors. The proof expands its indicator into eight characters. The three pair terms have zero sum, and the three single terms and one triple term have magnitude $\sqrt q$.

This scale is attained in the actual punctured graph. In dimension at least six, the first basis vector in each of three coordinate pairs gives an all-blue triangle. Its joint blue class contains exactly $q/8+\sqrt q/2$ points on the full cube. The origin is its only deleted point, so its common blue neighborhood contains exactly $q/8+\sqrt q/2-1$ vertices. The same switching can shift a degree by order $\sqrt q$. The earlier constant-slack predecessor bounds were proved for the original coloring. The switched result quantifies the range of attainable fluctuations for a different explicit coloring.

Every full signed row sums to $+\sqrt q$ and every triple correlation is $+\sqrt q$ or $-\sqrt q$. For every three distinct vertices, irrespective of the colors between them, the full all-blue class therefore has exactly $q/8+\sqrt q/4$ or $q/8+\sqrt q/2$ points. The origin and three pins account for at most four deletions. For $q\ge1024$ every triple has strictly more than $q/8$ all-blue common neighbors in the actual graph.

For each fixed distinct pair, exactly half the full cube's possible third rows have positive signed triple correlation. The two repeated choices are positive. Among the remaining $q-2$ choices, exactly $q/2-2$ give the larger full all-blue cell, and $q/2$ give the smaller one.

## Verification and scope

`BinaryFibers`, `BinaryGraphCaps`, `BinaryScales`, `BinaryCapacity`, `BinaryScaleBarrier`, `BinaryIsotropic`, `BinaryTriple`, `BinaryThirdScale`, `BinaryTripleException`, and `BinaryTriplePatterns` have 48 warning-as-error Lean 4.33.1 audits in their adjacent receipts. They use only pinned Lean core imports. Each receipt records the source and compiled-object hashes, exact compiler command, complete output, and axiom list. `BinaryNative` transfers the enumerated graph and its bounds to Mathlib's `SimpleGraph` API, under a separate hosted check.

`BinaryBent`, `BinarySwitched`, `BinarySwitchSharp`, `BinarySwitchGram`, `BinarySwitchFrequency`, `BinaryBlueSurplus`, and `BinaryBlueHistogram` add 27 warning-as-error audits for the switched family. They include the full Walsh expansion, orthogonality, every row sum and triple correlation, an exact blue-triangle count, and the two possible all-blue fiber sizes.

The deterministic programs `check_binary_barrier.py` and `binary_triple_census.py` reproduce the adjacent JSON records. The finite window-and-handshake census covers 3,844 ordered parameter pairs through 64. The proofs of the diagonal local tests and of three-pin rejection cover arbitrarily large scales. The open parent theorem still requires a proof of convergence, or a proof of nonconvergence, for the actual diagonal Ramsey numbers.
