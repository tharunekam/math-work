# Elementary finite-field proof of the all-place classification

The local criterion for $C_{u,v}$ can be proved using cyclicity of finite-field multiplicative groups, elementary linear algebra, and Hensel lifting. The two steps below replace both uses of the genus-one Weil bound in the earlier proof. They apply to every $N=24n$ with nonzero integer $n$.

## The two affine cubic images always meet when $AB$ is a unit

For a prime $p\ge5$ and $c\in\mathbf F_p^\times$, write $T_c(t)=t^3-ct$. Its image contains exactly
$$ \frac{2p+\chi(-3)}{3} $$
elements, where $\chi$ is the quadratic character. Each image value has a simple preimage. To prove the formula, factor $T_c(x)-T_c(y)=(x-y)(x^2+xy+y^2-c)$. The affine conic on the right has $p-\chi(-3)$ points: write $(2x+y)^2+3y^2=4c$. If $-3$ is a square the expression factors into two linear forms whose nonzero product is fixed, giving $p-1$ points. Otherwise it is the norm from $\mathbf F_{p^2}$, whose nonzero fibers contain $p+1$ elements.

Write $a_i$ for the number of values with exactly $i$ distinct preimages, $i=1,2,3$. The size-two fibers each have one double root; conversely each critical point produces such a fiber since $t^3-ct$ has no triple-root translate. Thus the number of diagonal points on the conic is $a_2$. Counting ordered off-diagonal pairs gives
$$p-\chi(-3)=a_2+2a_2+6a_3,\qquad p=a_1+2a_2+3a_3.$$
Subtracting yields $a_1+a_2+a_3=(2p+\chi(-3))/3$. A double root always leaves a different simple root, explaining the simple-preimage assertion. One can also obtain the sufficient strict-majority bound from Cauchy–Schwarz: the total number of collisions is at most $2p+1$, and $(p-1)(2p+1)<2p^2$.

When $p\nmid AB$, the images of $Ax^3-Bx$ and $y^3-y+N$ both have more than $p/2$ elements. They intersect in $\mathbf F_p$, and the second cubic has a simple preimage at the common value. Hence the primitive-ratio equation has a smooth affine solution, which lifts to $\mathbf Z_p$. This includes the small primes 5 and 7. If $p\mid A$ but $p\nmid B$, the first side is linear with invertible coefficient; that case was already direct.

## Every nonzero finite-field element is a binary norm value

At an inert prime $p$, choose a root $\theta\in\mathbf F_{p^3}$ of $t^3-t-N$. Then
$$H(y,z)=y^3-yz^2+Nz^3=\operatorname{Norm}_{\mathbf F_{p^3}/\mathbf F_p}(y+\theta z).$$
We show that this binary form represents every element of $\mathbf F_p^\times$. For $p\equiv2\pmod3$ this follows by taking $z=0$, since cubing permutes $\mathbf F_p^\times$.

Suppose $p\equiv1\pmod3$. Let $G=\mathbf F_{p^3}^\times/\mathbf F_p^\times$ and $S=\mathbf P(\operatorname{span}_{\mathbf F_p}(1,\theta))$. Then $G$ is a cyclic group of order $p^2+p+1$, and $S$ is a projective line of size $p+1$. For each $g\in G\setminus\{1\}$, $S$ and $gS$ are distinct lines: a non-scalar representative of $g$ generates the degree-three field, so multiplication by it cannot preserve a nonzero proper vector subspace. Two distinct two-dimensional subspaces of a three-dimensional vector space meet in one projective point. Thus exactly one ordered pair $(s,t)\in S^2$ has $s/t=g$. This is the projective-plane Singer difference-set property, here proved directly.

Norm modulo cubes gives a surjective map $G\to\mathbf F_p^\times/(\mathbf F_p^\times)^3$ because the finite-field norm is surjective and multiplying by a scalar scales the norm by a cube. Let $n_0,n_1,n_2$ count the elements of $S$ in the three cosets. They sum to $p+1$. Counting the pairs whose quotient lies in the kernel gives
$$\sum_{i=0}^2n_i^2=(p+1)+\frac{p^2+p+1}{3}-1=\frac{p^2+4p+1}{3}.$$
If any $n_i=0$, the two remaining counts give $\sum_i n_i^2\ge (p+1)^2/2$, contradicting $(p-1)^2>0$. Therefore all three norm cosets are represented. Scaling $y,z$ by a scalar realizes any prescribed element of the corresponding coset exactly. In the rescaled equation $H(y,z)=\overline{A/p^{3t}}\ne0$, Euler's identity $yH_y+zH_z=3H$ supplies a nonzero derivative. This gives the required Hensel lift.

Together with the elementary valuation argument at inert divisors of $u+v$, these results prove the complete rational and integral local equivalences. They require no discriminant factorization and no case list of bad reductions. `elementary-audit.mjs` checks the value-set formula and simple-root property for all 21,438 nonzero constants in all prime fields from 5 through 499. It independently checks all 23 nontrivial norm-coset examples for 8782 in the same range. The proofs above apply to every prime.
