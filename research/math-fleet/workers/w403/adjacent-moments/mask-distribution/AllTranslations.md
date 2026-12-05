# Almost every exceptional support is excluded at every translation

**Theorem.** Put $h=\lfloor w/3\rfloor$, $L=\lfloor h/2\rfloor$. For $w\ge96$, the fraction of odd masks $1\le n<2^w$ for which there exists **any shift $R\ge1$ and any finite ordinary support** with the same moment as the exceptional support at minimum weight $M=2^R$ is bounded by
$$\min(1,(w+1)[4\exp(-L^2/(128(w-1)))+2\exp(-L/8)]).$$
For exact-width masks multiply by two. The bound decreases exponentially with width, including the least absolute index zero and arbitrary cardinalities, gaps and parities. This theorem leaves individual exceptions to the estimate unresolved.

## Distribution of the derivative

Write $W_d(a)$ for the moment on the mask $a$ with scaling $M$. In MaskDistribution.md the maps $(W_d-1)/M$ for odd $d$ are isometries onto $\mathbb Z_2$, by their linear term and an $M$ multiple of a 1-Lipschitz remainder. This still holds at $R=1$. Thus the unique ordinary decoder $z_R(a)$ with $W_1(z_R(a))=W_3(a)$ satisfies $z_R(a)=3a+M H(a)$ with $H$ 1-Lipschitz.

Define $\lambda(a)=3 W_4(a)/W_2(z_R(a))$ in $\mathbb Z_2$. Then $(\lambda(a)-3)/(2M)$ is an isometry onto $\mathbb Z_2$. Indeed $W_4(a)-W_2(z_R(a))=-2Ma+2M^2 K(a)$ with $K$ 1-Lipschitz. The linear terms are $4Ma-2M z_R(a)$, and all rising-factorial coefficients of degree at least two in either expansion are even. For $V=W_2(z_R(a))$, the odd unit $V^{-1}=1+MJ(a)$ has $J$ 1-Lipschitz because $(V-1)/M$ is 1-Lipschitz and inversion preserves odd-unit valuations of differences. Thus $(\lambda-3)/(2M)=-3a+M K'(a)$ with $K'$ 1-Lipschitz, giving both exact difference valuations and a permutation at each precision. For uniform odd $a$ of $u\ge2h$ bits and $R+2\le2h$, the slope modulo $2^{2h}$ is therefore uniform on one residue class modulo $2^{R+2}$.

## Affine high words without any restriction on the intercept

Suppose $1\le R\le L$, put $B=2^h$, $Q=B^2$ and $u=w-h\ge2h$. Choose the prefix $a$ uniformly odd in $[1,2^u)$ and the suffix $x$ uniformly in $[0,B)$ independently. Write $n=a+2^u x$, $p=z_R(a)\bmod2^u$, and $z_R(n)=p+2^u y$. For a prefix-dependent $A$,
$$ y\equiv A+\lambda(a)x\pmod Q.$$
Selecting one tail factor in the exceptional moment contributes $3M2^u xW_4(a)$; at least two tail factors contribute a multiple of $(M2^u)^2$. The ordinary counterpart is $M2^u yW_2(p)$ with the same error divisibility. The constant difference is divisible by $M2^u$, so division, reduction modulo $Q\mid M2^u$ and inversion of the odd $W_2(p)$ prove the formula. Replacing $p$ by $z_R(a)$ in its denominator preserves that residue. Finite truncations justify these manipulations with infinite masks. The upper $h$ bits of this $2h$-bit affine residue are ordinary indices immediately beyond the whole exceptional mask.

For fixed $a$, let $N_j$ count the $x$ landing in the $j$-th consecutive interval of $B$ residues of $\mathbb Z/Q$. Then
$$\mathbb E_a\sum_j N_j^2\le3B+h2^{R+3}\le4B.$$
Indeed a pair in one interval has circular separation less than $B$. For a difference $1\le d<B$, write $v=v_2(d)$. The slope uniformity makes $\lambda d$ uniform in a coset of spacing $2^{v+R+2}\le Q$. Two intervals of length $B$ cover the permitted separations, giving probability at most $2/B+2^{v+R+3}/B^2$. Sum over $2(B-d)$ ordered pairs and $B$ diagonal pairs, using $\sum_{d=1}^{B-1}2^{v_2(d)}=hB/2$. Finally $8h\le2^{h/2}$ for $h\ge32$. The intercept may depend arbitrarily on the prefix.

The fraction of $h$-bit words in the set $D$ with fewer than $h/4$ ones is at most $\exp(-h/8)$. By Cauchy–Schwarz in the interval index and again over prefixes,
$$\Pr(\text{high word in }D)\le B^{-1}\sqrt{|D|\,\mathbb E_a\sum_jN_j^2}\le2\exp(-h/16).$$
The bottom $w$ bits of both the input and its ordinary decoder are uniform odd masks, separately. Apply the four one-sided count and index-sum estimates from MaskDistribution.md with tolerances $h/16$ and $wh/16$. Outside an event of measure at most $4\exp(-h^2/[128(w-1)])+2\exp(-h/16)$ the forced ordinary cardinality exceeds the exceptional cardinality by at least $h/8$, and the ordinary index sum exceeds the exceptional one by at least $wh/8$. Thus any finite ordinary support would have at least two more factors and at least the exceptional product, contradicting the strict leading moment comparison.

For $R>L$, the earlier fixed-shift estimate has parameter $\min(w,R)-1\ge L$. One common event handles all $R\ge w+1$ as established there. Since $h\ge2L$, all individual probabilities meet the stated bound divided by $w+1$. There are at most $w+1$ events. This proves the theorem.

affine-tails.js tests the uniform low slope distribution and the affine identity against the original integer moments for every indicated prefix and suffix, including the least exponent $R=1$. The proof above is independent of the finite checks.
