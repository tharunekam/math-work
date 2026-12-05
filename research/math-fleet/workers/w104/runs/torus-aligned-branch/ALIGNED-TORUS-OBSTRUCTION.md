# An aligned-rotation obstruction for power-map derivatives

Let $3\le u\le D$ be odd, $q=2^m$, $K=\mathbb F_q$, and $L=\mathbb F_{q^2}$. Consider a positive exponent $d$ satisfying
$$
d\equiv D\pmod {q-1},\qquad d\equiv\pm u\pmod {q+1}.
$$
The criterion below produces six distinct inputs at a single derivative output over $L$ for every $q\ge16D^6$. It applies, in particular, to $u=3$ and every odd non-Gold, non-Kasami $D\ge3$. Together with the companion result for $d\equiv2^aD\bmod(q-1)$, $1\le a<m$, this covers every ground rotation for these pairs over sufficiently large fields. The companion paper proves the nonaligned cases and supplies the general trace-side parametrization. [Independent torus rotations, f6158826](https://github.com/tharunekam/math-work/blob/f6158826935226b34adc71c52e0aecfaa04f7b68/research/math-fleet/workers/w104/runs/norm-trace-census/kasami-ground/INDEPENDENT-TORUS-ROTATIONS.md).

## The criterion

Write $F_j(X)=X^j+(X+1)^j=P_j(X^2+X)$, with $P_0=0$, $P_1=1$, and $P_{j+2}=P_{j+1}+ZP_j$. For odd $j>1$, $P_j$ is monic of degree $(j-1)/2$ and $P'_j(0)=F'_j(0)=1$. The zeros of $F_j$ are simple, as $X/(X+1)$ parametrizes them by the nonidentity $j$-th roots of unity. The zeros of $P_j$ are simple as well.

Suppose $D$ is neither $2^i+1$ nor $2^{2i}-2^i+1$. Put
$$
k=(D-u)/2,\qquad M=(D-1)/2,\qquad G(T)=T^kP_u(T),\qquad s=\deg G'.
$$
The derivative is nonzero. For even $k$, this follows from $P'_u(0)=1$. For odd $k$, it follows from the constant term of $P_u+TP'_u$. Assume the following two conditions.

1. $2s\ge M$.
2. The finite nonzero geometric branch values of $P_D$ and $G$ are disjoint.

Then for every $2^m\ge16D^6$ the derivative $x\mapsto x^d+(x+1)^d$ has a fibre of size at least six. Condition 2 is decidable over $\mathbb F_2$. Take the binary resultants of each polynomial minus $Y$ and its derivative in the input variable, remove factors $Y$, and test their gcd.

## Four ground inputs and two extension inputs

By Hernando and McGuire, $X^D$ is APN for only finitely many binary field degrees. The curve
$$
F_D(X)=F_D(X'),\qquad X'\ne X,\quad X'\ne X+1
$$
therefore has a geometric component defined over $\mathbb F_2$. Indeed, APN failure scales to increment one and supplies such points for every sufficiently large prime degree. Take a prime larger than the lengths of geometric component orbits and the residue degrees of all intersection points between distinct components. A point over this prime-degree field must lie on a stable component or must be rational over $\mathbb F_2$ at a component intersection. The two displayed inequalities exclude the latter. Write $C$ for the smooth projective model of a stable component, with common output $Y$. Its map to the $Y$-line is finite separable. It is étale above zero because the physical map $F_D$ and its fibre product are étale there. Its finite branch values lie among those of $P_D$, since $X\mapsto X^2+X$ is étale on the affine line. [Hernando and McGuire, Journal of Algebra 343 (2011), 78–92](https://doi.org/10.1016/j.jalgebra.2011.06.019).

For the positive sign choose $\eta\in K$ of absolute trace one and put $T=W^2+W+\eta$. For $W\in K$ the two roots $v,v+1$ of $v^2+v=T^2$ belong to $L\setminus K$ and satisfy $v^q=v+1$, $N(v)=N(v+1)=T^2$. Write $d=u+(q+1)c$. The derivative at either root equals
$$
N(v)^c F_u(v)=T^{2c}P_u(T)^2=T^{D-u}P_u(T)^2=G(T)^2,
$$
since $2c\equiv D-u\bmod(q-1)$ and $T\ne0$. Whenever a rational point on $C$ has $F_D(X)=F_D(X')=G(T)$, the squares of $X,X+1,X',X'+1$ give four distinct ground inputs at output $G(T)^2$. Replacing $d$ by $qd$ negates the torus residue, preserves the ground residue and conjugates the output, which proves both signs.

## Independence of the covers

Over algebraically closed constants, the physical cover $H(W)=G(W^2+W+\eta)$ is a polynomial of degree $e=2M$. Its finite branch values are contained in those of $G$. It has a unique pole at infinity. The different exponent of a separable degree-$e$ polynomial $H$ at this pole is $2e-2-\deg H'$, by differentiating $1/H(1/z)$. Hence
$$
\delta_\infty=4M-2-2s.
$$
In the local normal closure, inertia acts faithfully and transitively on the $e$ sheets. Any nontrivial upper wild subgroup is normal in inertia and has orbits of equal size at least two on those sheets. The codimension of invariants of the permutation representation is therefore at least $e/2$. The integral of this codimension in positive upper numbering is its Swan conductor $\delta_\infty-e+1$, by the conductor–discriminant formula. The maximal upper break is thus at most
$$
2(\delta_\infty-e+1)/e=(2M-1-2s)/M<1.
$$

A common normal subcover of $C$ and $H$ can ramify only at infinity, by the disjointness of finite branching and the unramified zero fibre of $C$. Upper numbering is compatible with quotients. A nontrivial Galois cover with group $J$ and a single branch at infinity cannot have largest upper break $b<1$. Indeed, if inertia has size $e_0>1$, Hilbert's different formula gives
$$
\delta/e_0=1-1/e_0+\int_0^\infty (1-1/|I^v|)\,dv
 \le(1-1/e_0)(1+b)<2-2/e_0.
$$
Riemann–Hurwitz would give $2g-2<-2|J|/e_0\le-2$. An everywhere-unramified cover of the projective line is also trivial. Thus the two normal closures are geometrically linearly disjoint, and their normalized fibre product is geometrically integral over $K$.

## The aligned threshold

Let $h\le D-1$ be the plane degree of the chosen ground component. Then $g_C\le(D-2)(D-3)/2$ and its output map has degree $b\le h(D-1)\le(D-1)^2$. The two fields generate the normalized product. Castelnuovo–Severi bounds its genus by
$$
g\le(D-1)g_C+(b-1)(D-2)<3D^3/2 .
$$
The two excluded diagonals and the line at infinity account for at most $3h$ geometric places on $C$ by Bézout. They have at most $3h(D-1)$ preimages on the product, including all poles of $W$. When $\sqrt q\ge4D^3$, Hasse–Weil gives more points than this excluded set, uniformly in $\eta$. Thus the physical inputs exist for every $q\ge16D^6$. [Stichtenoth, Algebraic Function Fields and Codes, Theorem 3.11.3](https://doi.org/10.1007/978-3-540-76878-4).

## Infinite families and exact census

For a Gold torus residue $u=2^r+1$, the folded polynomial is $P_u=1+\sum_{i=0}^{r-1}T^{2^i}$. For even $k$ we have $G'=T^k$. If $D\equiv u\bmod4$ and $D>2u-3$, the inequality and branch-disjointness conditions both hold. For a Mersenne residue $u=2^r-1\ge3$, the identity $TP_u=\sum_{i=0}^{r-1}T^{2^i}$ gives $P_u+TP'_u=1$. For odd $k$ we obtain $G'=T^{k-1}$. The criterion holds when $D\equiv u+2\bmod4$ and $D>2u+1$.

At $u=3$ both identities apply. Every odd nongold, non-Kasami $D\ge3$ is at least seven, and every such $D$ congruent to one modulo four is at least nine. Hence every such $D$ meets its corresponding condition. The $16D^6$ bound is for the aligned rotation. The all-rotation statement also uses the companion theorem's bound for the nonaligned cases.

The exact census contains **3,314** eligible pairs with $3\le D\le255$ and $3\le u\le\min(D,63)$. Exactly **2,361** satisfy the criterion, including all **117** eligible ground exponents at $u=3$. The final column of the CSV reports whether this sufficient test succeeds.

The standard-library checker computes the minimal polynomial of the residue of $f(T)$ in $\mathbb F_2[T]/(f')$ from the first dependence of its powers. Its geometric roots are precisely the critical values of $f$, by reduction at each maximal ideal of this finite algebra. The checker also tests overlap by input-side composition and gcd. An independent SymPy-based program constructs each $P_j$ from binomial coefficients, factors the critical input polynomials, and multiplies Frobenius conjugates of the corresponding output field elements. The two methods agreed on all 3,314 pairs. Polynomial bit $i$ denotes the coefficient of degree $i$.
