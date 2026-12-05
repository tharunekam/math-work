# Square-free edge events under convergent coordinate flips

Let $(\Omega,\mathcal F,\mu)$ be a probability space. Write $R_i$ for
the action on functions and events of commuting measure-preserving
involutions. For each $i$ let $X_i$ be an event satisfying $R_iX_i=X_i$
modulo null sets. Interpret $X_i$ as presence of the $i$-edge at a
random vertex. Assume the square-free condition, for $i\ne j$,

$$
 \mu(X_i\cap R_jX_i\cap X_j\cap R_iX_j)=0.
$$

**Theorem.** Suppose that along distinct indices $i_k$, the operators
$R_{i_k}$ tend strongly on $L^2(\mu)$ to a measure-preserving
involution $R$. Every weak subsequential limit $f$ of
$\mathbf 1_{X_{i_k}}$ satisfies $f\le1/2$ almost everywhere. In
particular, for every fixed measurable event $V$,

$$
 \limsup_{k\to\infty}\mu(V\cap X_{i_k})\le \tfrac12\mu(V).
$$

**Proof.** Pass to a subsequence on which $f_i=\mathbf 1_{X_i}$
converges weakly to $f$, retaining the index $i$ for the subsequence.
The function $f$ lies in $[0,1]$ almost everywhere. Since $R_if_i=f_i$,
for any test function $h\in L^2$ we have
$\langle f_i,h\rangle=\langle f_i,R_i h\rangle$. Strong convergence
on the fixed $h$ and weak convergence of $f_i$ give $Rf=f$.

Fix an index $i$ in the subsequence, and set
$S_{ij}=X_i\cap R_jX_i$, $S_i=X_i\cap RX_i$.
As $j\to\infty$, $\mu(S_{ij}\mathbin{\triangle}S_i)\to0$ by strong
convergence on $f_i$. The square-free condition says
$f_j+R_i f_j\le1$ almost everywhere on $S_{ij}$ for $j\ne i$.
Integrate against any nonnegative bounded test function supported on
$S_i$. Replacing $S_{ij}$ by $S_i$ costs at most the test function's
supremum norm times $\mu(S_{ij}\mathbin{\triangle}S_i)$ in the
integral of $f_j+R_i f_j-1$. Weak convergence in $j$ now gives

$$
 f+R_i f\le1 \quad\text{almost everywhere on }S_i .
$$

If $f>1/2$ on a set of positive measure, there is a $\delta>0$ such
that $V=\{f>1/2+\delta\}$ has positive measure. The event $V$ is
$R$-invariant. Inclusion-exclusion inside $V$ gives

$$
 \liminf_i \mu(V\cap S_i)\ge \lim_i\big(2\mu(V\cap X_i)-\mu(V)\big)
       =2\int_V f\,d\mu-\mu(V)>0 .
$$

On $V\cap S_i$, however, the pointwise inequality forces
$f-R_if\ge 2\delta$. Strong convergence on $f$ implies
$\|R_if-f\|_2\to0$, and thus $\mu(V\cap S_i)\to0$, a contradiction.
The assertion for a fixed event follows by taking a subsequence attaining
its limsup and using weak sequential compactness of bounded sets in a
Hilbert space.

## Two applications

On the product cube $\{0,1\}^{\mathbb N}$ with its usual product
probability measure of independent unbiased bits, individual bit flips
$R_i$ converge strongly to the identity. Indeed, eventually they fix
each function of finitely many bits, and those functions are dense in
$L^2$. Every measurable square-free edge assignment on this product
therefore satisfies the conditional bound above.

An infinite translated-facet tower from the accompanying note has
the same conditional bound. Take the inverse limit of its finite binary
groups and the linear maps $(x,b)\mapsto x+bt_j$, with the compatible
uniform probability measures. An old axis $i$ is an element $g_i$ of
this compact group: at dimensions where the axis exists take the
corresponding unit vector, and at smaller dimensions its linear
projection. Let $R_i$ be translation by $g_i$. The presence event $X_i$
is the pullback of the incidence indicator at a stage containing that
axis. The two translated facets ensure all later pullbacks agree with
the actual old-edge indicator. Mixed squares give precisely the stated
square-free condition. Every sequence $(g_i)$ has a convergent
subsequence, and translations along a convergent subsequence act
strongly on $L^2$, as is seen first on functions of one finite
projection and then by density. Applying the theorem along a subsequence
attaining the limsup proves the assertion for any fixed measurable
conditioning event.

This argument establishes a restriction on how high-density coordinate
classes could persist in a probability model. A general limit of finite
square-free cube graphs need not be represented by edge events on the
ordinary measurable product cube with the usual coordinate actions.
An unconditional application to Erdős 86 would require controlling those
actions or some other argument for their noncompact part.

## Upper facets with arbitrary extra edges

Keep the translations defining the same inverse-limit group. Allow the
actual upper facet $B_k$ to differ from $A_k^{t_k}$, requiring the
resulting graph $A_{k+1}$ to remain square-free. For an old axis $i$
let

$$
 \ell_{k,i}=2^{-k}\big|
 \{e\in E(A_k^{t_k})\setminus E(B_k): e\text{ is in axis }i\}
 \big|.
$$

Assume each old axis has finite cumulative loss from its introduction.
This gives a square-free limiting family of events $X_i$ on the compact
group. Indeed let $f_{n,i}$ be the pullback of the true edge-incidence
indicator in direction $i$ at stage $n$, whenever the axis exists.
In going from $k$ to $k+1$, the probability that it changes from one
to zero is precisely $\ell_{k,i}$. Each lost undirected edge contributes
two endpoints of the upper facet, and the lower facet agrees exactly.
By the first Borel–Cantelli lemma there are almost surely only finitely
many downward changes at a fixed axis. A binary sequence with this
property stabilizes, since an upward change after the last downward one
persists. Write $\mathbf 1_{X_i}$ for the almost-sure limit.

Every $f_{n,i}$ is invariant under the group translation by $g_i$.
The limiting events inherit this invariance. For fixed distinct $i,j$,
their four translated incidence indicators converge almost everywhere
after discarding the finitely many translated null sets. Their product
is zero at every finite stage that contains both directions, so the
limit also satisfies the square-free condition. The compact-action
theorem gives $\limsup_i\mu(X_i)\le 1/2$.

In particular, the edge densities of the actual graphs satisfy

$$
 \rho(A_n)
 \le \frac1n\sum_{i=1}^n\mu(X_i)
    +\frac1n\sum_{i=1}^n\sum_{k\ge n}\ell_{k,i}.
$$

To see this, if $f_{n,i}=1$ and the eventual value is zero then a
downward change in direction $i$ occurs at some $k\ge n$. The union
bound gives the displayed inequality after averaging in $i$.

Consequently, if the double sum is $o(n)$ then
$\limsup_n\rho(A_n)\le1/2$. Exact upper-facet containment
$A_k^{t_k}\subseteq B_k$ makes all losses zero, with no bound needed on
the number of edges added. For a newly introduced axis $i>m$, the same
argument bounds its crossing density at birth by
$\mu(X_i)+\sum_{k\ge i}\ell_{k,i}$. If these individual tails tend
to zero, the crossing-density conclusion holds as well. All loss
conditions are hypotheses on the tower and are additional to
square-freeness.
