# Invariant adjacency operators and the finite-square constraints

## Status and scope

This is an ordinary Hilbert-space argument, independently reviewed within
the research run, not a Lean certificate or a new density bound. The full
strong limits below are needed before squaring the averages. Their ranges
need not consist of permutation-invariant functions. The limiting operators
preserve that subspace, which is the property used here.

## 1. Setup

Let `Omega` be the space of edge configurations on the cube of finite
subsets of the natural numbers. Let `mu` be a probability law invariant
under finite coordinate permutations and finite bit translations, and
concentrated on square-free configurations. Work in real `L2(mu)`.

Write `U_i` for the unitary induced by translating the root by `{i}`, and
`X_i` for the indicator of the edge from the root to `{i}`. Define

\[
A_i=M_{X_i}U_i,
\qquad T_n=\frac1n\sum_{i=1}^n A_i,
\qquad K_n=\frac1n\sum_{i=1}^n U_i,
\qquad \Theta_n=\frac1n\sum_{i=1}^nX_i.
\]

The unordered root edge is fixed by its own translation, so `U_i X_i=X_i`.
Consequently `A_i` is self-adjoint, positivity-preserving, and contractive,
with `A_i^2=M_(X_i)`. Also `U_i^2=I`, and distinct translations commute.
All `T_n,K_n` have norm at most one. The finite permutation unitaries
satisfy `V_sigma A_i V_sigma^(-1)=A_(sigma(i))`, and likewise for `U_i`.

## 2. Strong convergence on the full space

Let `f` be a finite cylinder function, and choose `m` containing all
coordinate indices occurring in its cylinder. Every finite permutation
fixing the first `m` coordinates fixes `f`. The vectors

\[
\xi_i=A_i f,\qquad i>m,
\]

therefore have a common squared norm `d` and a common off-diagonal inner
product `c`. The latter is real; interchanging two tail indices interchanges
the two vectors. For the tail averages
`B_N=N^(-1) sum_(i=m+1)^(m+N) xi_i`, direct expansion gives, for `N>=M`,

\[
\|B_N-B_M\|_2^2=(d-c)\left(\frac1M-\frac1N\right).
\]

Here `d-c>=0`, for example by expanding `||xi_i-xi_j||^2`.
Thus the tail averages are Cauchy. The first `m` summands in `T_n f` have
norm at most `m||f||/n`, and the normalization of the remaining tail tends
to one. Hence `T_n f` converges strongly.

Cylinder functions are dense in `L2(mu)` because the edge index set is
countable and its cylinders generate the sigma algebra. The uniform bound
`||T_n||<=1` extends convergence to every `f`: approximate by a cylinder
`g` and bound `||T_n f-T_l f||` by
`2||f-g||+||T_n g-T_l g||`. This defines a bounded strong limit
`T_tilde`. Replacing `A_i` with `U_i` proves a full strong limit `K_tilde`
in exactly the same way. Both limits are self-adjoint contractions and
positivity-preserving, by passage to the limit in inner products and in
the closed positive cone of `L2`.

For each fixed finite permutation `sigma`, both averages commute with
`V_sigma` once `n` contains its support. Their limits therefore commute
with every finite permutation.

## 3. Compression to the invariant subspace

Let `H0` be the subspace invariant under every finite coordinate
permutation, and let `P` be its orthogonal projection. Let `P_n` average
the finite group `S_n`. These projections decrease to `P` strongly.
For `f` in `H0`, averaging the orbit of direction `1` gives the exact
identities

\[
T_n f=P_n A_1 f,\qquad K_n f=P_n U_1 f.
\]

The limiting operators preserve `H0`, and their restrictions are

\[
T=(P A_1 P)|_{H0},\qquad K=(P U_1 P)|_{H0}.
\]

In particular `T1=Theta`, the strong limit of the root empirical degrees,
and `K1=1`. The degree variable `Theta` belongs to `[0,1]` and need not be
constant.

This compression does not identify the full-space limits with `P A_1 P`
and `P U_1 P`. For example, thin a randomly gauged odd-face graph by iid
nontrivial direction marks `Z_i`. The marks are measurable from the edge
configuration almost surely: a marked direction has retained edges, and
an unmarked direction has none. Translations leave every `Z_i` fixed, so
`K_tilde Z_1=Z_1`, although `Z_1` is not invariant under coordinate
permutations. With Bernoulli`(p)` direction marks, the root degree limit
is `p/2`, so also `T_tilde Z_1=(p/2)Z_1`. Thus an invariant-range assertion
would be false for either full-space limit.

## 4. The square constraint and its exact finite correction

For distinct directions `i,j`, the two products in
`A_i A_j+A_j A_i` evaluate at the same translated endpoint. Their
coefficients are the two retained two-step paths around the coordinate
face. Square-freeness says at most one coefficient is one. Therefore,
for every nonnegative `f`,

\[
(A_iA_j+A_jA_i)f\le U_iU_j f.
\]

Summing over ordered distinct pairs and restoring the diagonal gives

\[
2T_n^2 f\le K_n^2 f+
 \frac1n(2\Theta_n-1)f\le K_n^2 f+\frac1n f.
\tag{1}
\]

Uniform boundedness and full strong convergence imply convergence of the
squares. Explicitly,
`||T_n^2 f-T_tilde^2 f||` is at most
`||T_n|| ||T_n f-T_tilde f||+||(T_n-T_tilde)T_tilde f||`.
The same holds for `K_n`. Passing in (1) through the closed positive cone,
then restricting to `H0`, proves

\[
\boxed{2T^2\le K^2.}
\tag{2}
\]

The order in (1),(2) is the lattice order on positivity-preserving
operators: the inequality holds after applying the difference to every
nonnegative function. It is not asserted as a Loewner quadratic-form
inequality for arbitrary signed functions.

Since `H0` is a closed sublattice, norm monotonicity for positive operators
does apply. Thus `2||T^2||<=||K^2||<=1`, and self-adjointness gives
`||T||<=1/sqrt(2)`. Applying (2) to the constant function and integrating
also gives `E[Theta^2]<=1/2`. These are familiar two-step bounds, not the
desired half-density bound.

## 5. A sharper constant-vector inequality from neighbor degrees

In a finite square-free `H` contained in `Q_n`, fix a vertex `v` of degree
`d`. Its nonbacktracking retained two-step walks number

\[
\sum_{u\in N_H(v)}(d_H(u)-1).
\]

For an unordered coordinate pair with both root edges retained, at most
one continuation is allowed. For a pair with exactly one root edge
retained, at most one continuation is possible. With neither root edge
retained there is none. There are `binom(d,2)` pairs of the first kind
and `d(n-d)` of the second. Hence

\[
\sum_{u\in N_H(v)}(d_H(u)-1)
 \le\binom d2+d(n-d)
 =d(n-1)-\binom d2.
\tag{3}
\]

Applying (3) to the first `n` directions of a sampled infinite
configuration yields

\[
T_n\Theta_n\le\Theta_n-\frac12\Theta_n^2
                         +\frac1{2n}\Theta_n.
\]

Here `T_n Theta_n=T_n^2 1` converges strongly to `T Theta`.
Also `Theta_n^2` converges strongly to `Theta^2`, because all these
variables lie in `[0,1]`. Passing to the limit gives

\[
\boxed{T\Theta\le\Theta-\frac12\Theta^2.}
\tag{4}
\]

Set `rho=E[Theta]` and `q=E[Theta^2]`. Self-adjointness and `T1=Theta`
give `E[T Theta]=q`. Integrating (4) therefore gives
`q<=rho-q/2`, or `q<=(2/3)rho`. Together with `rho^2<=q` and `rho>=0`,
this recovers the known `rho<=2/3` bound.

## 6. The two limiting operators need not commute

Use the invariant graphon-thinning construction from
`INVARIANT_LAW_STRUCTURE_AND_LIMITS.md`, with kernel `W(u,v)=uv`.
The configuration is a randomly gauged fully frustrated signing,
further retained using iid vertex labels and edge coins. Distinct far
translated cylinders have disjoint underlying variables. Therefore the
full translation-average operator `K_tilde` is the projection onto
constants.

The root empirical degree is `Theta=U_0/4` and `rho=1/8`, where `U_0`
is the uniform root label. This variable is measurable from the edge
configuration through the empirical degree itself. On `H0`,

\[
KT1=K\Theta=\frac18\mathbf1,
\qquad TK1=T1=\Theta,
\]

so `K` and `T` do not commute. Neither joint diagonalization nor
replacing `K` by the identity on all invariant functions is justified.
The square and neighbor-degree inequalities above remain valid, but a
new unrestricted structural inequality is still needed to reach density
one half.
