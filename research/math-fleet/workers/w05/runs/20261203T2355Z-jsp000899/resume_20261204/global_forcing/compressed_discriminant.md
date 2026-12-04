# Compressing parity comparisons to occupied ramified residues

Suppose an inclusion-minimal counterexample to the no-three-collinear half-distance bound has $n=2d+2$ sites and rational squared-distance ratios. Use the primitive integral binary norm form $Q=aX^2+bXY+cY^2$ and the positive lattice discriminant $H=4ac-b^2$ from [the parity lattice theorem](../concurrent_review/parity_lattice_discriminant.md). Then each odd prime $p$ with $t=v_p(H)>0$ satisfies the strengthened bound

\[
 p^{\lceil t/2\rceil}\le 2^d-1.
\]

In particular at the first open order $n=18$ the upper bound is 255, applying to the primitive lattice discriminant and hence also to its ramified prime divisors. The five-point and smaller-order exceptional numerics do not enter: here $d\ge8$.

Choose the basis so that $p\nmid a$ and put $L(X,Y)=2aX+bY$, $N=p^{\lceil t/2\rceil}$. For lattice edge vectors $v,w$ of the same squared length, the identity $4aQ=L^2+HY^2$ shows that the product $(L(v)-L(w))(L(v)+L(w))$ is divisible by $p^t$. Thus $L(v)\equiv L(w)$ or $L(v)\equiv-L(w)\pmod N$, including when a factor vanishes. The map on sites given by $L\bmod N$ has image $A\subseteq\mathbb Z/N\mathbb Z$. Its differences generate the group: site differences generate the lattice and $2a$ is a $p$-unit. Each of the $d$ positive squared lengths contributes at most two opposite residues to $A-A$, hence $|A-A|\le2d+1$.

Let $H_0$ be the stabilizer of $A-A$ under translation, $h=|H_0|$, and let $u$ be the number of occupied cosets in the image of $A$ modulo $H_0$. By Kneser's inequality $h(2u-1)\le |A-A|\le2d+1$. If the quotient is trivial then $N=h\le2d+1\le2^d-1$. Otherwise the quotient is the cyclic group of order $N/h>1$, the surviving differences still generate it, and $u\ge2$. [DeVos, Theorem 1, Kneser's inequality](https://arxiv.org/abs/1303.3539)

Compute the binary incidence comparison row for each pair of equal-length edges, reduced to the $u$ occupied residue classes. The kernel of the comparison matrix consists precisely of the constants: a binary labeling in the kernel lifts to one on the sites in the kernel of the original comparisons, and that kernel consists of the constants by the parity lattice theorem. Select $u-1$ binary independent rows, fix one residue class as root, and delete its column. The rows then form a nonsingular square matrix over $\mathbb F_2$, since each original row had even coordinate sum. In each row choose the sign of the second directed edge so the two signed residue differences sum to zero modulo $N/h$. Such a choice exists by the congruence modulo $N$ already proved. Over the integers, form the corresponding matrix of signed sums of the two reduced directed incidence rows. Its determinant $D$ is odd and nonzero because its binary reduction is the selected nonsingular matrix. Each term of its row-multilinear expansion is a reduced graph incidence determinant, $0$ or $\pm1$, including zero when a selected edge collapses to a loop. Hence $|D|\le2^{u-1}-1$.

Subtract the root residue from the $u$ labels. The resulting vector in $\mathbb Z/(N/h)\mathbb Z$ on the nonroot classes lies in the signed matrix's kernel. At least one component is a unit since the differences generate this cyclic $p$-group. Applying the adjugate therefore yields $N/h\mid D$. This proves the sharper pattern-dependent statement $N\le h(2^{u-1}-1)$.

If $h=1$, Kneser's bound gives $u-1\le d$, as required. If $h>1$, then $h\ge3$ and $d-(u-1)\ge(h-1)(u-1/2)\ge h-1\ge\log_2 h$. Thus $h(2^{u-1}-1)\le2^d-h\le2^d-1$ also in this case.

This eliminates all potential rational-palette counterexamples with a ramified prime power in the newly excluded range. It still admits the small discriminants, including 3 and 7, and is not the original bound for arbitrary real point sets.
