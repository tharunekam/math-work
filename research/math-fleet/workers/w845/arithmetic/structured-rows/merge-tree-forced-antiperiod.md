# Forced antiperiodicity for a flat binary merge-tree numerator

Let $D(X)=\prod_{k=1}^9(1-X^k)$ and $T=10080$. Write $p_n=[X^n](1/D)\bmod 2$. Over $\mathbf F_2$, $D$ divides $1+X^T$. Indeed each odd cyclotomic part has order dividing $315$, and the largest root multiplicity is $21\le32$. The parity sequence is therefore $T$-periodic. For any multiple $L$ of $T$, put $K_L=(1+X^L)/D$ over $\mathbf F_2$. Its first $L$ coefficients are $p_0,\ldots,p_{L-1}$.

**Support rigidity.** Suppose $G$ is a cyclic length-$L$ binary vector, $DG=0$ cyclically, and $G_n=0$ whenever $p_n=0$. Then $G$ is zero or $K_L$. In the cyclic polynomial ring the kernel consists precisely of $K_L U$ for $\deg U<45$, by cancellation in $\mathbf F_2[X]$. These products have degree below $L$. Their zero-coordinate conditions are $\sum_{j=0}^{44} p_{n-j}U_j=0$, where $p_m=0$ for $m<0$ in these first coefficients. Gaussian elimination using only the following 44 zero positions through degree 86 has rank 44:

2, 8, 9, 11, 13, 17, 18, 20, 21, 22, 24, 28, 29, 30, 32, 33, 34, 37, 38, 39, 40, 41, 42, 43, 44, 47, 50, 51, 52, 54, 56, 57, 59, 61, 62, 63, 64, 65, 70, 72, 73, 75, 83, 86.

The constant $U=1$ is in the kernel, establishing the assertion.

**Folded product.** Take any binary LCM merge tree of final weight $W=2L$, with $T\mid L$. Write $Q$ for the product of its chosen normalized signed blocks. Every internal local width $L_v$ divides $L$. Then
$$D Q=0\quad\text{in }(\mathbf Z/4)[X]/(X^L-1).$$
To prove this first put every block sign positive, obtaining $H$. Telescoping as integer formal series gives
$$
D H=(1-X^{2L})\prod_v\frac{1-X^{L_v}}{1+X^{L_v}}.
$$
Each ratio is congruent modulo four to $1+2\sum_{j\ge1}X^{jL_v}$. The constant contribution vanishes upon folding. For each remaining single sum, $(1+X^{2L})\sum_{j\ge1}X^{jL_v}$ over $\mathbf F_2$ is the finite sum of powers $X^{jL_v}$ for $1\le j\le 2L/L_v$; its two equal folded blocks cancel. This verifies the all-plus assertion. Modulo four, changing the sign at one block coefficient alters $D Q$ by twice a monomial times $D(H/S_i)$, where $S_i=(1+X^{L_v})/(1+X^{w_i})$ denotes the corresponding all-plus block over $\mathbf F_2$. Here $D(H/S_i)=(1+X^{2L})/S_i$ is divisible by $1+X^L$, because $S_i$ itself divides $1+X^L$. Multiple sign changes add modulo four, proving the claim.

**Flatness forces opposite halves.** Since $Q\bmod2=(1+X^{2L})/D$, its two length-$L$ halves have identical parity $p$. Fold $Q$ cyclically at length $L$. All folded coefficients are even, and their halves modulo two give a binary vector $G$ annihilated by $D$ by the folded product identity. A flat $Q$ has $G_n=0$ wherever $p_n=0$. On $p_n=1$, $G_n$ records whether the two signs agree. Support rigidity forces all signs to agree across the halves, or all signs to be opposite.

The first alternative would make $1+X^L$ divide $Q$ over $\mathbf Z$. Put $s=v_2(L)$. The irreducible polynomial $\Phi_{2^{s+1}}(X)=1+X^{2^s}$ divides $1+X^L$, hence would divide an individual block. But the multiplicity of $X=1$ in that block modulo two is exactly $2^{v_2(L_v)}-2^{v_2(w_i)}<2^s$, whereas the cyclotomic polynomial has multiplicity $2^s$. Therefore
$$Q(X)=(1-X^L)U(X),\qquad \deg U=L-45.$$
In particular $Q(1)=0$ and the signs of every possible flat numerator in this family are globally antiperiodic at its half length. The existing $W=10080$ exclusion covers the only tree weight for which $T\nmid W/2$. The larger periods may still satisfy the necessary antiperiodicity condition.
