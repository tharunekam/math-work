# Bounded sums from a finite-rank circle group; a sparse radius-two test

Status: ordinary proof for a restricted construction, not Lean and not
a solution of Erdős 661. This applies to sums of multiple possibly
nontorsion phases. It is not the elementary one-term observation that
a fixed circle has many pinned distances.

## 1. Statement

Let Gamma be any subgroup of the complex unit circle of multiplicative
rank r (the Q-dimension after tensoring its quotient by torsion with Q).
Let E be a finite nonempty menu of nonzero complex coefficients, and
S_k(Gamma,E) the set of sums of at most k terms e gamma with e in E,
gamma in Gamma. Include the empty sum 0.

For each fixed positive k there is an absolute constant C_k, independent
of the particular group, coefficients, pins and n, such that if A,B are
n-point complex sets and A subset S_k(Gamma,E), then

    |D(A,B)| >= n exp(-C_k (r+1+log(1+|E|))).                       (1)

The opposing B is arbitrary. For fixed k,|E| and r=o(log log n),
(1) is stronger than n/sqrt(log n) by a factor tending to infinity.
In particular a bounded-rank sequence cannot supply Erdős 661 via
such a family. The large constants prohibit useful numerical conclusions
for ordinary finite-sized experiments.

## 2. Bounding monomial fibers with a unit equation

Primary input: J.-H. Evertse, H.P. Schlickewei, W.M. Schmidt,
"Linear equations in variables which lie in a multiplicative group",
Annals of Mathematics 155 (2002), 807--836, Theorem 1.1:
https://annals.math.princeton.edu/2002/155-3/p04
https://arxiv.org/pdf/math/0409604

Over C, the number of nondegenerate solutions of
sum_{i=1}^m a_i X_i=1 in a subgroup of (C^*)^m of rank t is at most
exp((6m)^(3m)(t+1)), for nonzero coefficients; nondegenerate means no
nonempty subsum on the left vanishes. We only use the exponential in
t with m fixed. The one-variable case is immediate.

Fix j<=k, coefficients e_i in E, center b outside S_(k-1)(Gamma,E),
and radius R>=0. In particular b!=0. A tuple in Gamma^j gives a
point on the pin circle precisely when it satisfies

    f(X)=(sum e_i X_i-b)(sum bar(e_i) X_i^(-1)-bar(b))-R^2=0.       (2)

In expanding f as a Laurent polynomial combine equal exponent vectors
and omit zero coefficients. The support is contained in the finite,
j-dependent set {0, +/-epsilon_i, epsilon_i-epsilon_h : i!=h}, where
epsilon_i are the standard basis. The polynomial is nonzero: for j>=2
an offdiagonal term has nonzero coefficient e_i bar(e_h); for j=1
use b!=0. Let m_0 be its number of nonzero monomials, bounded in terms
of k alone.

For every solution X, partition the terms into inclusion-minimal
zero-sum blocks. Such a partition exists by successively removing
a minimal vanishing subsum. It is not required to be unique. Every
block has at least two terms. The number of possible partitions is
bounded in terms of m_0 only.

In each block fix an exponent a_0. Divide the zero equation by
minus its a_0 term, obtaining a nondegenerate equation of the form

    sum_{a!=a_0} c_a X^(a-a_0)=1.

The tuple of these monomials lies in a homomorphic image of Gamma^j,
of rank at most j r. By the cited theorem, the number of possible
tuples of values for this block is at most exp(O_k(r+1)). Repeating
over the bounded number of blocks, and over all partitions, gives at
most exp(O_k(r+1)) possible patterns for the values of the monomials
X^(a-a_0). Coefficients from (2) need not lie in Gamma.

Each pattern specifies an ordinary algebraic monomial fiber in
(C^*)^j, either empty or a coset of the kernel of a monomial map.
All its points satisfy f=0, because every prescribed block sum
vanishes identically after factoring out its chosen base monomial.
This kernel can be disconnected. The number of its connected
components is bounded by a k-dependent constant: the integer rows
are chosen from differences of the fixed finite support above; there
are only finitely many possible matrices, and the Smith normal form
of any one of them gives a finite torsion subgroup of the cokernel
of its row lattice. Equivalently, in monomial coordinates the
nontrivial equations are individual finite root equations followed
by free torus coordinates.

Retain only components that actually meet Gamma^j. For each such
component choose a base point delta in that intersection. It is then
delta times a connected subtorus and can be parameterized as

    X_i=delta_i t^{v_i},  delta_i in Gamma, v_i integer vectors.

Choosing this base point in Gamma, rather than merely in its division
hull, is necessary for the subsequent shorter-sum conclusion.

On the compact unit torus of t, all X_i have absolute value one and
(2) says g(t)=sum e_i delta_i t^{v_i}-b has constant modulus R.
A Laurent polynomial of constant modulus is zero or a monomial:
choose an integer one-parameter restriction separating its finitely
many exponents; the extreme nonzero Fourier coefficient of |g|^2
rules out two or more surviving terms.

If the geometric sum varies on this component, g is a nonconstant
monomial. Its constant coefficient must vanish, so

    b = sum_{i:v_i=0} e_i delta_i in S_(j-1)(Gamma,E).

This contradicts the choice of b. Thus each retained component gives
at most one geometric value of the sum. The number of components
was exp(O_k(r+1)), irrespective of how many tuples map to the same
geometric point or how large each component's intersection with
Gamma^j may be.

Finally sum over j<=k and at most |E|^j coefficient tuples and add the
empty sum. Each circle about a pin b outside S_(k-1) meets S_k in
at most exp(O_k(r+1+log(1+|E|))) geometric points. If B has such a
pin, (1) follows. Otherwise B subset S_(k-1); swap the colors and
induct. The base k=0 has at most the point 0. Taking a maximum over
j<=k preserves the displayed dependence.

## 3. Application to nonabelian CM points at the radius-two threshold

Let K/F be CM quadratic, with one chosen planar embedding. Suppose
every point x of A is an algebraic integer in K and every conjugate
of x has absolute value <=2. There is no bound on [K:Q]. For each
nonzero x, the elementary Kronecker calculation in
fb0f692531ea6b7a2ffe61124852e425fa04e9b3 gives a root of unity theta_x
such that

    x bar(x)=(1-theta_x)(1-theta_x^(-1)).

Take gamma_x=x/(1-theta_x) in the chosen complex embedding: it has
absolute value one. The two identities

    x=gamma_x - gamma_x theta_x,
    gamma_x^2 = -theta_x^(-1) * x/bar(x)                             (3)

follow by multiplication. The first places every point of A inside
S_2(Gamma,{1}), where Gamma is generated by all roots of unity
together with the finitely many gamma_x. The second shows

    rank Gamma = rank < x/bar(x) : x in A, x!=0 >.                   (4)

Indeed squaring multiplies the classes modulo torsion by two and does
not affect their rational rank; the additional factors in (3) are
torsion. This works whether or not theta_x belongs to K.

The rank on the right of (4) is computable entirely in K. For each
conjugate pair of split primes choose an orientation P. The valuation
vector for x/bar(x) has coordinate

    v_P(x)-v_bar(P)(x).

At conjugation-fixed primes it is zero and the other coordinates
are the negatives on the opposite prime. The valuation map on
norm-one elements of K has kernel the norm-one integral units;
all their conjugates have absolute value one so these are precisely
the roots of unity. Thus (4) is exactly the Q-rank of these integer
valuation-imbalance vectors across x in A. There is no class-group
surjectivity assumption.

Write that rank as r_A. Applying (1) with k=2 and |E|=1 proves

    |D(A,B)| >= n exp(-C(r_A+1))                                    (5)

for arbitrary n-point B and an absolute C. If both colors lie in
threshold windows, one may use min(r_A,r_B). Thus every proposed
sparse, nonabelian radius-two solution must eventually have each
color's phase rank of order at least log log n: along a sequence with
a rank o(log log n), (5) prevents the desired little-o bound.
The conclusion is a necessary condition, not a sufficient construction.

More generally one may test k-fold sparse sums of any finite rich shell
of unit phases in a rank-r multiplicative group by (1). This covers
nontorsion geometric progressions and bounded-rank products of such
progressions. It does not bound the high-rank regime by a linear
palette constant uniform in r, or configurations needing k to grow.
