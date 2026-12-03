# A finite dyadic construction for the matrix obstruction

This gives a replacement for the Toeplitz construction in the proof of [MathOverflow 387302](https://mathoverflow.net/questions/387302). The two-channel argument accepts a real unit-lower matrix $B$ whose symmetric part $G$ is positive definite, whose skew part has norm less than $1/2$ in the $G$ metric, and for which $\|G\|/\log N$ is unbounded in the matrix dimension $N$. The construction below uses finite real matrices throughout.

## The dyadic matrices

Start with the one-dimensional matrices $T_0=D_0=0$ and $P_0=1$. For an integer $m\ge0$, let each of $T=T_m$, $D=D_m$, $P=P_m$ have size $2^m$. Put
$$
 P_{m+1}=\tfrac12\begin{bmatrix}P&P\\P&P\end{bmatrix},\qquad
 T_{m+1}=\begin{bmatrix}T&0\\P&T\end{bmatrix},\qquad
 D_{m+1}=\begin{bmatrix}D&0\\0&D\end{bmatrix}
              +\tfrac12\begin{bmatrix}P&P\\-P&-P\end{bmatrix}.
$$
Here $P_m$ is the orthogonal projection onto the vector constant on all $2^m$ coordinates. In particular $0\le P_m\le I$ and $P_m^2=P_m=P_m^T$. Index the coordinates by binary words in lexicographic order, with the first block preceding the second. Then $T_m$ is strictly lower triangular.

Put $S_m=T_m+T_m^T$. The following identities and inequalities hold at every depth:
$$
\begin{gathered}
P_mD_m=0,\qquad D_m^TD_m\le mI,\qquad
T_m-T_m^T=D_m^T-D_m,\\
S_m+I-P_m\ \ge0,\qquad S_mP_m=mP_m.
\end{gathered}
$$
For the first identity, multiply the recursion for $D_{m+1}$ on the left by $P_{m+1}$. The off-diagonal update has opposite block rows and the remaining product vanishes by $P_mD_m=0$. The update has orthogonal range to the two copies of $D_m$ by the same identity. Its square in the Gram product is $P_{m+1}$, so $D_{m+1}^TD_{m+1}=\mathrm{diag}(D_m^TD_m,D_m^TD_m)+P_{m+1}$. The skew identity follows by block subtraction. For the positive semidefinite inequality, direct block addition gives
$$
 S_{m+1}+I-P_{m+1}=
 \mathrm{diag}(S_m+I-P_m,S_m+I-P_m)+P_{m+1}.
$$
Finally, $S_{m+1}P_{m+1}=(m+1)P_{m+1}$ follows blockwise from $S_mP_m=mP_m$ and $P_m^2=P_m$. All the base cases hold by the defining one-dimensional matrices.

In particular $S_m\ge-I$, while $\|(T_m-T_m^T)/2\|\le\|D_m\|\le\sqrt m$. For each integer $k\ge 1$ use $m=k^2$ and set $C=I+T_m/(32k)$. Write $H=(C+C^T)/2$ and $K=(C-C^T)/2$. Then $H\ge(63/64)I$, $\|K\|\le1/32$, and
$$
 HP_m=(1+k/64)P_m.
$$
The real skew matrix $J=H^{-1/2}KH^{-1/2}$ therefore has norm at most $2/63<1/31$.

## Tensor amplification

Let $B=C\otimes C\otimes C$ on the threefold product of the lexicographically ordered coordinates. This is unit lower triangular and has dimension $N=2^{3k^2}$. Write $G=(B+B^T)/2$ and $V=(B-B^T)/2$. Congruence by $(H^{-1/2})^{\otimes3}$ sends $B$ to $(I+J)^{\otimes3}$. Expanding this tensor into eight terms, taking the Euclidean operator norm term by term, and using the tensor norm product formula shows that its distance to the identity is at most
$$
 \eta=(1+1/31)^3-1=2977/29791<1/8.
$$
Its symmetric part is bounded below by $(1-\eta)I$; its skew part has norm at most $\eta$. Writing $W=(H^{1/2})^{\otimes3}$ and undoing the congruence gives
$$
 G\ \ge (1-\eta) W^TW,\qquad
 |x^T V y|\ \le \eta\|Wx\|\|Wy\|
 \ \le \frac{\eta}{1-\eta} (x^TGx)^{1/2}(y^TGy)^{1/2}.
$$
Consequently $G$ is positive definite and $\|G^{-1/2}V G^{-1/2}\|\le \eta/(1-\eta)<1/2$.

Let $u$ be the unit constant vector at depth $m$. Since $u^T K u=0$, the equality $u^TCu=1+k/64$ holds. Evaluating $G$ at $u\otimes u\otimes u$ now gives $\|G\|\ge(1+k/64)^3$. The dimension of the eventual coupled matrix is $2N$, so $\log(2N)=(3k^2+1)\log2$. This norm lower bound divided by $\log(2N)$ tends to infinity.

Substitution into the previously reviewed scalar LU coupling gives the same full disproof with a lower growth bound of order $(\log N)^{3/2}$. The Toeplitz construction gives the stronger $N^{1/4}$ bound. The [complete Lean proof](proofs/mo-387302.lean) formalizes this finite construction.
