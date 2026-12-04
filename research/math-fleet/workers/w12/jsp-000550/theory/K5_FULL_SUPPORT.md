# Every length-five transport cell is necessary at any height

**Theorem.** If disjoint length-five blocks $(n,n+5]$ and $(m,m+5]$ had the same LCM, each of the 25 pairs $(n+i,m+j)$ would be the unique owner in the two blocks of at least one common maximal prime power greater than 5. The 25 cells require at least 25 distinct prime bases. In particular, every cross-pair has a nontrivial gcd. This is a necessary condition on a hypothetical collision, and the full-occupancy case remains open.

Put $x=n+3$, $y=m+3$, $F(z)=z(z^2-1)(z^2-4)$ and $\mathcal C=\{-2,-1,0,1,2\}$. The usual reduction gives $aF(y)=bF(x)$ with $b/a\in\{2,3,4,6,12,3/2,4/3\}$. In particular $a\le3$, $b\le12$, and $\alpha=(b/a)^{1/5}$ has degree five. The monotonicity of $F(z)/z^5$ for $z\ge3$ gives $1<y/x<\alpha<2$. The extreme factors give $|\alpha-y/x|<6/x$. For each common maximal prime power $q_p=p^{v_p(L)}>5$, its unique owner pair corresponds to one grid node $(c,d)\in\mathcal C^2$, with $q_p\mid x-c,y-d$. Let $W_{cd}$ be the product of all such powers at that node, and $T$ the product over all nodes. The elementary defect bounds give, for $x\ge4$,
$$
 T\ge F(x)/(24\cdot60)>x^5/10^5 .
$$
The case $x=3$ is included in the bounded step below.

## An explicit degree-54 auxiliary for each missing node

Fix $a,b,c,d$ and put $t=X-c$, $B(X,Y)=aF(Y)-bF(X)$, $A_c(X)=F(X)/(X-c)$. The accompanying certificate supplies a nonzero integer polynomial $K(t,Y)$ of total degree at most 10 and $Y$-degree at most 4. Define
$$
 H(X,Y)=A_c(X)^{11}K(X-c,Y).
$$
It has total degree at most 54 and $Y$-degree at most 4. The coefficients of every one of the 175 polynomials $H$ have absolute value below $10^{79}$. For each case there is a positive integer $D<10^9$ such that, for every $e\in\mathcal C$ other than $d$,
$$
 D K(t,e+v) \ \in\
 \big(B(c+t,e+v),(t,v)^{11}\big)\ \subset\ \mathbb Z[t,v].
 \tag{1}
$$
The ideal notation means there is an integer polynomial multiplying $B$, with all remaining monomials of total degree at least 11. A direct coefficient verifier checks this identity for all 700 choices of the other branch.

Here is how to reconstruct the certificates. The rational truncated series $Z(t)$ with $Z(0)=d$ and $F(Z(t))=(b/a)F(c+t)\pmod {t^{11}}$ is unique, since $F'(d)\ne0$. Compute it one Taylor coefficient at a time. Let
$$
 J(Y,Z)=\frac{F(Y)-F(Z)}{Y-Z},
$$
a polynomial monic of degree four in $Y$. Choose an unknown polynomial $M(t)$ of degree at most ten. In $M(t)J(Y,Z(t))$ modulo $t^{11}$, require the coefficient of $Y^v$ to have degree at most $10-v$. This imposes $0+1+2+3+4=10$ homogeneous equations on 11 coefficients of $M$. A nonzero solution gives a nonzero $K$, because its $Y^4$ coefficient is $M(t)$. Clear denominators. On each of the other four branches $Z_e(0)=e$, the difference $Z_e-Z$ is a unit in $\mathbb Q[t]/(t^{11})$, so $J(Z_e,Z)=0$. This explains the imposed jets. The independent verifier establishes (1) directly by integer and rational arithmetic and computes the required denominator, without using branch-series computations.

Specifically, the verifier first translates $K(t,Y)$ to $K(t,e+v)$. Its linear divisor $B(c+t,e+v)$ starts with $aF'(e)v-bF'(c)t$. In successive total degrees zero through ten, eliminate the terms with positive $v$-degree by subtracting rational monomial multiples of $B$, starting with the largest $v$-degree. The pure $t$ term must then vanish exactly in every degree, which the verifier checks. Taking the LCM of all multiplier denominators proves (1). Multiplication by the linear factors of $A_c^{11}$ independently checks the coefficient height. The largest observed common jet denominator is $107{,}495{,}424$.

## The bound when a node is absent

Suppose $(c,d)$ is absent. For every maximal prime power assigned to a row $c'\ne c$, we have $q_p\mid A_c(x)$, so $q_p^{11}\mid H(x,y)$. A power assigned to $(c,e)$ with $e\ne d$ divides both $t=x-c$ and $v=y-e$. Evaluating (1) and using $B(x,y)=0$ gives $q_p^{11}\mid D H(x,y)$. The distinct prime bases are coprime, so
$$
 T^{11}\mid D H(x,y).
$$
There are at most 265 monomials of total degree at most 54 with $Y$-degree at most four. Since $y/x<2$,
$$
 |D H(x,y)|< 10^9\cdot265\cdot16\cdot10^{79} x^{54}<10^{92}x^{54}.
$$
Combining this with $T^{11}>x^{55}/10^{55}$ forces $H(x,y)=0$ whenever $x\ge10^{147}$.

Write $l=\deg H$ and $h(t)=H_l(1,t)$ for the top homogeneous part. Then $h$ is nonzero of degree at most four. Since $\alpha$ has degree five, $h(\alpha)\ne0$. Also $a\alpha$ is an algebraic integer, so $a^4h(\alpha)$ is a nonzero algebraic integer. All conjugates of $\alpha$ have absolute value less than two. Thus every conjugate of $a^4h(\alpha)$ has absolute value below $81\cdot5\cdot16\cdot10^{79}<10^{83}$. The norm is a nonzero integer, proving
$$
 |h(\alpha)|>1/(81\cdot10^{332})>10^{-334}.
$$
If $H(x,y)=0$, lower-degree terms give $|h(y/x)|\le265\cdot16\cdot10^{79}/x$. On $[1,2]$, $|h'|\le5\cdot4\cdot8\cdot10^{79}$. Therefore
$$
 |h(\alpha)|< (265\cdot16+6\cdot5\cdot4\cdot8)10^{79}/x<10^{83}/x .
$$
Hence $x<10^{417}$. Together the cases show that any hypothetical collision omitting the specified grid node has $x<10^{417}$, consequently $q=x/\gcd(x,y)<10^{417}$. The exhaustive determinant-strip verification through $q\le10^{2000}$ for all seven ratios excludes this entire range. This proves the theorem for all starts.

There is also an explicit lower size bound independent of whether the node is absent. For an arbitrary node, the same proof gives $(T/W_{cd})^{11}\mid D H(x,y)$. Every hypothetical collision has $q>10^{2000}$ following the bounded verification, hence $x>10^{2000}$, so the norm argument ensures $H(x,y)\ne0$. It follows that
$$
 W_{cd}>x^{1/11}/10^{14}>10^{167}.
$$
Here $5+92/11<14$ gives the first inequality. The statement concerns the product of maximal prime powers in a packet. A packet can consist of more than one prime power.

## Reproduction

Run the following in this directory.

    python3 k5_full_support.py
    python3 verify_k5_full_support.py
    python3 k5_support_cutoff.py --exponent 2000

The first program uses exact rational arithmetic and SymPy linear algebra to produce 175 small polynomial certificates. The second uses only the Python standard library to verify every jet identity by an independent polynomial-division method. Its input file records the coefficients of $K$, which uniquely determine $H$. The third uses the separately documented determinant-strip proof to finish the finite range. It checks 22,296 candidate directions and every scale window is empty.

The all-height result here strengthens the 15- and 20-cell bounds in the general transport-support note. Those preliminary bounds give shorter proofs and do not use the auxiliary-polynomial data file.

A second finite checker, based on Worley's approximation theorem and the exact quadratic in the integral scale, independently covers $q\le10^{500}>10^{417}$. It enumerated 44,771 directions, recovered six positive scales, and found no disjoint product solution. From the lane root the command is

    python3 a/k5_coverage_check.py --denominator-digits 500 --root-digits 1020 --out general/k5_worley_q500.json

This second cutoff suffices for full occupation. The larger $10^{2000}$ determinant-strip result is used for the numerical lower bound $10^{167}$ on each packet.
