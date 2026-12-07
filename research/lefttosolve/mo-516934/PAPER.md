# Covariance on divisibility chains and positive-definite extensions

Which real functions $c$ on the positive integers, normalized by $c(1)=1$, can satisfy $\operatorname{Cov}(Y_m,Y_n)=c(n/m)$ whenever $m\mid n$? The random variables have finite second moments. The question places no multiplicativity or sign restriction on $c$. Positive semidefiniteness on every divisibility chain is necessary and insufficient. We give an explicit counterexample and an intrinsic coefficient criterion for existence. For the particular data $c(n)=\mu(n)a^{\omega(n)}$, $0<a<1$, existence is equivalent to $a\leq1/2$. [Original MathOverflow question 516934](https://mathoverflow.net/questions/516934/positive-definite-functions-on-the-multiplicative-semigroup-of-positive-integers)

## The chain condition

Let $H$ be the Walsh matrix of order eight. Index both coordinates by the three-bit vectors and put $H_{ij}=(-1)^{i\cdot j}$, with dot product over $\mathbb F_2$. For distinct columns, translating the summation index by a coordinate at which the column labels differ reverses the sign of their product. Thus $H^{\mathsf T}H=8I$. Choose two lists of primes in the indicated order,

$$
(p_i)=(1009,1013,1019,1021,1031,1033,1039,1049),\qquad
(q_j)=(1051,1061,1063,1069,1087,1091,1093,1097).
$$

The 64 products $p_iq_j$ are distinct and all lie in $[B,2B)$ for $B=10^6$. Define $c(1)=1$, $c(p_iq_j)=H_{ij}/2$, and $c(n)=0$ elsewhere.

Fix a strictly increasing chain $k_1\mid\cdots\mid k_s$. For fixed $i$, the ratios $k_j/k_i$ for $j>i$ form a strictly increasing divisibility chain. Each successive ratio is at least twice its predecessor. At most one lies in $[B,2B)$. Reading backwards gives the same conclusion for the ratios $k_i/k_j$ with $j<i$. Thus the symmetric chain matrix $C$, whose entries at $i\le j$ are $c(k_j/k_i)$, has unit diagonal and $\sum_{j\ne i}|C_{ij}|\le1$ in every row. For every real vector $x$, the inequality $2|x_i x_j|\le x_i^2+x_j^2$ gives

$$
x^{\mathsf T}Cx\ \ge\ \sum_i\left(1-\sum_{j\ne i}|C_{ij}|\right)x_i^2\ \ge\ 0.
$$

This covers chains starting at 1 and at every other positive integer. Repeating a point repeats a row and its column. Summing the coefficients at each repeated point reduces its quadratic form to that of the corresponding strict chain.

## A finite obstruction to a covariance field

Put $L=\prod_i p_i$, $u_i=L/p_i$, and $v_j=Lq_j$. These are sixteen distinct positive integers, and $v_j/u_i=p_iq_j$. A covariance field would supply a positive semidefinite symmetric matrix $K$ on these indices with every diagonal entry one and with $K_{u_iv_j}=H_{ij}/2$.

For each $i$, test its quadratic form on $w_i=2e_{u_i}-\sum_jH_{ij}e_{v_j}$. Summing the eight evaluations and using $H^{\mathsf T}H=8I$ gives

$$
\sum_i w_i^{\mathsf T}K w_i
=4\sum_i K_{u_iu_i}-4\sum_{i,j}H_{ij}K_{u_iv_j}+8\sum_j K_{v_jv_j}
=32-128+64=-32 .
$$

Every summand must be nonnegative. This contradiction rules out even a finite completion and therefore rules out a random field. A positive-definite extension on the group of positive rationals would give a positive semidefinite Gram matrix on the same sixteen integers. For a complex extension, take real parts of its entries and use real test vectors. The prescribed entries remain the same.

## An existence criterion using only the coefficients

Write $\nu_p(n)$ for the exponent of $p$ in $n$, let $T=\prod_p\mathbb T$, and set $z^n=\prod_p z_p^{\nu_p(n)}$ for $z\in T$. Only finitely many exponents are nonzero. A necessary and sufficient condition for a positive-definite group extension is that every finitely supported complex family $(a_n)$ satisfies

$$
\left|\sum_n a_n c(n)\right|
\le \max_{z\in T}\left|\sum_n a_n z^n\right|. \tag{1}
$$

The group coordinates used here and in the Lean proof are explicit. Send a positive rational $u/v$ to the finitely supported integer vector $(\nu_p(u)-\nu_p(v))_p$. Cross multiplication and unique factorization show that the vector is independent of the chosen fraction. Conversely, send a finitely supported vector $(e_p)_p$ to the positive rational $\prod_{e_p>0}p^{e_p}/\prod_{e_p<0}p^{-e_p}$. Unique factorization makes these maps inverse and sends multiplication of rationals to addition of vectors. In particular the kernel at vectors $r,s$ evaluates the group moment at $s-r$, the coordinates of the quotient. A positive integer $n$ has vector $(\nu_p(n))_p$.

Only finitely many circle coordinates enter each test. If an extension exists, Bochner's theorem for the discrete abelian group $\mathbb Q_{>0}$ represents it by a probability measure on $T$. Integration gives (1). Conversely, (1) makes the rule $\sum a_nz^n\mapsto\sum a_nc(n)$ well defined and contractive on the span of the positive monomials. Its value on the unit gives norm exactly one. Extend it by the complex Hahn–Banach theorem to a norm-one functional on $C(T)$. A norm-one functional sending the unit to 1 is positive, so the Riesz representation theorem gives a probability measure. Its moments at all group elements give the required extension.

The covariance and extension formulations agree even for an initially nonstationary field. Given an extension, draw $z$ from its representing measure and draw an independent uniform phase $\theta$ on the circle. Put $Y_n=\sqrt2\,\mathrm{Re}(\theta z^n)$. These variables have mean zero, and their covariance equals the real part of the moment at $n/m$.

Conversely, let $K$ be the covariance matrix of a field on the positive integers. Its entries have magnitude at most one. Enumerate the primes in increasing order and let $D_t=(p_1\cdots p_t)^t$. For any fixed finite list of positive rationals $r$, all the $D_t r$ are integers for sufficiently large $t$. A diagonal subsequence over the countable set of rational pairs makes the bounded entries $K(D_t r,D_t s)$ converge to a positive semidefinite kernel $K_0(r,s)$ with diagonal one. For $s/r$ a positive integer it retains $c(s/r)$. The sets $F_t=\{\prod_{j=1}^t p_j^{e_j}:-t\le e_j\le t\}$ form a Følner sequence. For a fixed positive rational $g$, only finitely many exponent intervals shift in $gF_t$, by fixed amounts, so $|gF_t\mathbin{\triangle}F_t|/|F_t|\to0$. Average $K_0(hr,hs)$ over $h\in F_t$ and take another diagonal subsequence. The limit is positive semidefinite, preserves the prescribed entries, and is invariant under simultaneous multiplication by $g$ by the symmetric-difference estimate. Its first row is the desired positive-definite extension. Related work of Bakonyi and Timotin gives a sufficient extension condition through chordality of a Cayley graph. [Bakonyi and Timotin, *Extensions of positive definite functions on amenable groups*](https://arxiv.org/abs/0808.1273)

## The Möbius data

Fix $0<a<1$. The value $\mu(n)a^{\omega(n)}$ is $(-a)^r$ on a product of $r$ distinct primes and vanishes when a prime square divides $n$. On $s$ consecutive powers $1,p,\ldots,p^{s-1}$, its matrix has diagonal one, adjacent entries $-a$, and zero elsewhere. The all-ones test gives $s-2a(s-1)$. For $a>1/2$ this becomes negative for large $s$.

For $0<a\le1/2$, define $g(0)=1$, $g(1)=g(-1)=-a$, and $g(t)=0$ otherwise. The kernel $g(r-s)$ on $\mathbb Z$ is positive semidefinite. Indeed, if $e_r$ are the standard orthonormal vectors in $\ell^2(\mathbb Z)$, then

$$
g(r-s)=(1-2a)\langle e_r,e_s\rangle+
a\langle e_r-e_{r+1},e_s-e_{s+1}\rangle .
$$

Both coefficients are nonnegative, including at the endpoint. For each positive rational $x$ set $\phi(x)=\prod_p g(\nu_p(x))$ using signed integer valuations. Only finitely many factors differ from one. On any finite list of rationals the resulting Gram matrix is the entrywise product of finitely many positive semidefinite valuation kernels. This matrix is positive semidefinite by the Schur product theorem, equivalently by taking tensor products of the respective Gram vectors. On positive integers $\phi$ has exactly the prescribed Möbius values. This proves the threshold, including $a=1/2$.

## Verification

Lean checked the explicit integer counterexample, including positivity on finite divisibility chains and the obstruction to every global positive semidefinite completion. It also checked the sharp Möbius extension threshold on the direct sum of the prime-exponent groups, including equality with the standard arithmetic functions $\mu(n)a^{\omega(n)}$ for every positive integer $n$. The coefficient criterion (1), its Hahn–Banach and measure-representation proof, and the passage between random fields and group extensions are mathematical proofs given in this paper. The coordinate identification with positive rationals is justified above by unique factorization. [Lean checker run](https://github.com/tharunekam/math-work/actions/runs/47407121385/job/145300554193)
