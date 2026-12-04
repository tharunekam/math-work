# Compatible odd-core block substitutions preserve the linear defect scale

This scoped result concerns a specific product construction, not an
arbitrary square-free graph or an arbitrary regularization. In particular
it does not prove a defect bound for all star/direction-normal graphs.

## 1. Construction and exact mixed-face legality

Let H be a square-free subgraph of Q_n, with edge sign
`tau_i(x)=2*1_H(x,x+i)-1`, invariant under flipping bit i. Replace axis i
by a block Q_(m_i), and project each block to its parity bit. For a
singleton block use the identically positive internal sign. For a
nontrivial block use a fixed undirected signed cube `sigma^(i)` in
which every coordinate face has sign product -1. Its internal signs
depend only on that block. The resulting graph on `Q_n'`,
`n'=sum_i m_i`, has signs

\[
s_{i,a}(z)=\tau_i(\operatorname{parity}(z))\,
            \sigma^{(i)}_a(z_i).
\]

Within a block the base sign is constant, so each internal face retains
an odd number of edges and cannot be full.

For a base `(i,j)` face, let the two parallel i signs be `u0,u1` and
the two j signs be `v0,v1`. In a product face each i sign is multiplied
by the same chosen internal i-edge sign a, and each j sign by the same
chosen internal j-edge sign b. A full product face exists above this
base face **if and only if**

\[
u_0=u_1=u,\quad v_0=v_1=v,
\quad u\text{ occurs on an internal i-edge},
\quad v\text{ occurs on an internal j-edge}.
\tag{1}
\]

Necessity is immediate. For sufficiency, independently choose internal
edges of signs u and v in the two blocks. Their Cartesian square
projects onto the chosen base face, and the other blocks can be fixed
at any vertices with the required parities. This directly proves the
attainability direction, without assuming a particular core sign occurs
in every coordinate or at every root.

Every nontrivial odd-face cube has both a positive and a negative edge:
one of its faces already has odd sign product and four edges. Therefore,
for two nontrivial blocks in a square-free product, no base face in
their two axes may have both parallel pairs constant. Since the base
is square-free, the forbidden base patterns here are exactly an empty
face and a face with two opposite retained edges. If only i is
nontrivial and j is a positive singleton, (1) instead forbids the
parallel-constant pattern with both j-edges retained. This is exactly
the extra `L_i(C,C)=empty` condition in the single-axis construction.

## 2. The pairwise orthogonality forced by compatibility

Use a uniform base vertex x and write `h(x)=sum_i tau_i(x)=2d_H(x)-n`.
On one `(i,j)` face, average `tau_i tau_j` over its four corners. The
average is +1 for an empty face, -1 for two opposite retained edges,
and zero for one edge, two adjacent edges, or three edges. Hence

\[
c_{ij}:=\mathbb E\,\tau_i\tau_j
=\Pr(\text{empty }ij\text{-face})
-\Pr(\text{opposite-two }ij\text{-face}).
\tag{2}
\]

If I is the set of nontrivial blocks and the product is square-free,
Section 1 shows that

\[
c_{ij}=0\qquad(i,j\in I,\ i\ne j).
\tag{3}
\]

Thus the base signs of the simultaneously amplified axes are pairwise
orthogonal in L2. This conclusion needs neither star normality nor any
independence assumption on the base graph.

## 3. Exact defect transport for arbitrary fixed odd cores

Let `T_i(z_i)=sum_a sigma_a^(i)(z_i)` be the signed internal degree and
`lambda_i=E T_i`. For a positive singleton, `T_i=lambda_i=1`.
The mean of T_i on either parity class equals lambda_i: each undirected
signed edge contributes once on each side. Every odd face has zero
average product of its two incident directional signs over its four
corners. Expanding the square therefore gives

\[
\mathbb E T_i^2=m_i,\qquad |\lambda_i|\le\sqrt{m_i}.
\tag{4}
\]

The product's signed degree is `h'=sum_i tau_i T_i`. Conditional on all
base parity bits, the block variables are independent and have means
lambda_i. The square terms use `tau_i^2=1` and (4); the mixed terms
use these conditional means. Thus, for a compatible square-free product,

\[
\frac{D'}{2^{n'}}=\frac14\sum_{i<j}\lambda_i\lambda_j c_{ij},
\qquad
\frac D{2^n}=\frac14\sum_{i<j}c_{ij}.
\tag{5}
\]

Write `w_i=lambda_i-1` for i in I. All terms with two distinct indices
in I vanish by (3). Subtracting in (5) therefore gives the exact identity

\[
\boxed{\quad
\frac{D'}{2^{n'}}-\frac D{2^n}
=\frac14\sum_{i\in I}w_i(\mathbb E[h\tau_i]-1).
\quad}
\tag{6}
\]

This identity remains valid for nonregular odd cores; only their signed
mean degrees enter the defect transport. In the regular case
`T_i=lambda_i`, so (3) also gives

\[
\left\|h'-h\right\|_2^2=\sum_{i\in I}w_i^2
\]

after lifting base functions via the parity map.

## 4. Consequences: no large defect amplification from a nonpositive base

By (3) the random variable `Z=sum_(i in I) w_i tau_i` has
`E Z^2=sum_i w_i^2`. Cauchy applied to (6) gives

\[
\frac{D'}{2^{n'}}
\le\frac D{2^n}+\frac14\left[
\sqrt{n+8D/2^n}\sqrt{\sum_{i\in I}w_i^2}
-\sum_{i\in I}w_i\right].
\tag{7}
\]

Suppose first that each nontrivial core has `lambda_i>=1`; this includes
the positive regular odd cores used in the product experiment. Then
`0<=w_i` and, by (4),

\[
w_i^2\le(\sqrt{m_i}-1)^2\le m_i-1,
\qquad \sum_iw_i^2\le n'-n.
\]

If `D<=0`, (7) and `2 sqrt(n(n'-n))<=n'` show

\[
\boxed{\qquad D'\le 2^{n'}\frac{n'}8.\qquad}
\tag{8}
\]

For arbitrary signed odd cores, including a negative signed mean,
the weaker linear-scale conclusion still holds. Indeed
`|w_i|<=sqrt(m_i)+1<=2sqrt(m_i)` and `sum |w_i|<=2n'`, whence
`sum w_i^2<=4n'`. For `D<=0`, (7) then gives

\[
D'/2^{n'}\le (2\sqrt{nn'}+2n')/4\le n'.
\tag{9}
\]

These are bounds for a single compatible simultaneous block
substitution. They do not assert that arbitrary repeated constructions
with changing bases retain the same constant or that all local normal
forms arise from this operation.

For a single positive regular core of dimension m replacing direction i,
write `Q_i=2D_i` and `M=2^(n-1)`. Since
`Q_i/M=E[h tau_i]-1`, (6) becomes

\[
\frac{D'}{2^{n+m-1}}
=\frac D{2^n}+\frac{\sqrt m-1}{4}\frac{Q_i}{2^{n-1}}.
\tag{10}
\]

If `D<=0`, Cauchy bounds `Q_i/M<=sqrt(n)-1`. Thus an individual
positive directional term can indeed produce positive total defect,
but a nonpositive-defect base cannot be amplified beyond the linear
normalized scale by this construction.
