# Absolutely continuous limiting coordinate joinings

Use the square-free measure-preserving involutions and invariant edge
events in the mixing-actions note. One may pass to the countably
generated factor of all group translates of the edge events, so the
probability spaces below may be taken standard.

**Theorem.** Suppose, along distinct coordinates, the unweighted laws
of $(x,R_i x)$ converge on measurable rectangles to a probability
joining $\lambda$ absolutely continuous with respect to $\mu\otimes\mu$.
Then $\limsup_i\mu(X_i)\le1/2$ along those coordinates.

## Relatively independent pairs of atoms

First suppose $\Omega$ is partitioned into at most countably many
measurable atoms of a factor, of positive masses. Let $g$ be a
mass-preserving involution of these atoms. Assume each $R_i$ eventually
maps any given atom $A$ exactly to $C=gA$, up to null sets, and that
with $\mu_A,\mu_C$ the normalized restrictions,

$$
 \mu_A(D\cap R_i E)\longrightarrow\mu_A(D)\mu_C(E)
       \qquad (D\subseteq A,\ E\subseteq C).
$$

The designation as an atom is relative to the factor: the probability
space inside it can be nonatomic. For $A=C$, restriction to $A$
gives the product-mixing argument directly. For $A\ne C$, discard a
finite prefix so that all flips used below interchange $A$ and $C$.
We prove $\limsup_i\mu_A(X_i)\le1/2$. Since $R_iX_i=X_i$ and the
atom masses agree, $\mu_A(X_i)=\mu_C(X_i)$.

Pass to a subsequence along which this probability tends to its limsup
$p$. As in the product-mixing proof, the weighted laws of $(x,R_i x)$
for $x$ sampled from $\mu_A$, with weight $\mathbf 1_{X_i}(x)$, have a
further rectangle limit with density $0\le W\le1$ against
$\mu_A\otimes\mu_C$. Swapping the vertices gives the transpose for
$x$ sampled from $\mu_C$. The two marginals of $W$ have densities
$f_A,f_C$ respectively. They are the weak limits of $\mathbf 1_{X_i}$
on those two conditional spaces, and both have integral $p$.

For fixed $k$ in the subsequence, set $S=X_k\cap R_iX_k$.
Square-freeness gives $f_i+R_k f_i\le1$ on $S$ for $i\ne k$, where
$f_i=\mathbf1_{X_i}$. The set $S$ is invariant under both $R_i$ and
$R_k$. The integral of $R_k f_i$ over $S$ under $\mu_A$ equals the
integral of $f_i$ over $S$ under $\mu_C$ by $R_k$-invariance of $S$.
The latter equals the corresponding integral under $\mu_A$, because
$R_i$ also interchanges the two atoms and preserves both $f_i$ and
$S$. Consequently $2\int_S f_i\,d\mu_A\le\mu_A(S)$.

First let $i$ tend to infinity, using weighted and unweighted rectangle
convergence. Next let $k$ tend to infinity. Products of the two weakly
convergent indicators converge weakly on the product conditional space,
as follows by testing rectangles and using boundedness. The result is

$$
 2\int W(x,y)f_A(x)f_C(y)\,d\mu_A(x)d\mu_C(y)\le p^2.
$$

If $p>0$, the marginals under the probability density $W/p$ are
$f_A/p$ and $f_C/p$. Cauchy–Schwarz and Jensen, as in the three-edge
path inequality, give
$\mathbb E_{W/p}[(f_A f_C)^{-1/2}]\le1/p$ and
$\mathbb E_{W/p}[f_A f_C]\ge p^2$. Thus $2p^3\le p^2$. This proves
the half bound on each atom. Averaging first over finitely many atoms
and then letting their total mass tend to one gives the full result.

## Why absolute continuity gives such a factor

Let $P$ be the Markov operator of the joining $\lambda$. Thus
$\langle a,Pb\rangle=\int a(x)b(y)\,d\lambda(x,y)$ for real bounded
$a,b$. Rectangle convergence and density imply $R_i\to P$ weakly on
$L^2$. The operator $P$ is self-adjoint, preserves constants and
integrals, and commutes with every $R_j$.

Write $K=d\lambda/d(\mu\otimes\mu)\in L^1$. Conditional expectations
of $K$ on increasing finite product partitions converge to $K$ in
$L^1$. Their kernel operators are finite rank and remain contractions
on $L^\infty$, since all row and column integrals remain one. For
$|h|\le M$ the $L^1$ error of their outputs is at most $M$ times the
kernel $L^1$ error. The $L^\infty$ error is at most $2M$, giving a
uniform $L^2$ error tending to zero. In particular $P$ maps any
uniformly bounded, weakly converging sequence of inputs to strongly
converging outputs. For bounded $f$, it follows that

$$
 R_iPf=PR_i f\longrightarrow P^2 f\quad\hbox{strongly}.
$$

Since $\|R_i Pf\|_2=\|Pf\|_2$, the limit has that same norm. Extend
the norm equality to $L^2$ by density. Self-adjointness and
polarization then give $P^4=P^2$. Thus $Q=P^2$ is an orthogonal
projection, and the spectral theorem gives $PQ=QP=P$.

For completeness, $Q$ is conditional expectation onto a factor.
It is a unital integral-preserving Markov operator. If $b$ is a
bounded real fixed point, Jensen gives $Q(b^2)\ge b^2$. Equal
integrals imply equality almost everywhere. Thus bounded fixed
points form an algebra by polarization. The fixed space is closed
in $L^2$ and bounded fixed points are dense there by approximating
$Qf$ with $Q$ applied to bounded truncations of $f$. Approximation
of continuous functions on bounded intervals by polynomials and then
of level sets by bounded continuous functions shows the fixed space
is $L^2$ of the factor generated by these fixed points. Hence $Q$
is the orthogonal projection onto that factor, i.e. its conditional
expectation.

On the factor $P$ is an involution with Markov inverse $P$. For a
bounded factor function $b$, Jensen gives $P(b^2)\ge(Pb)^2$;
applying $P$ again and Jensen to $Pb$ forces equality. Equivalently,
the difference has zero integral since $P$ is an isometry on the
factor. Thus $P$ acts on this standard factor by a measure-preserving
involution $g$. The image of $\lambda$ on two copies of the factor
is concentrated on the graph of $g$: its integrals on rectangles
are precisely those of the pair $(z,gz)$. Absolute continuity of
$\lambda$ passes to this image. The graph over any nonatomic part
has product measure zero by Fubini, so the factor must be purely
atomic, up to measure zero.

Every $R_i$ commutes with $Q$, hence permutes the factor atoms.
On factor functions $b$ the strong convergence above applied to
$Pb$ says $R_i b\to Pb$ in $L^2$. Therefore $R_i A=gA$ eventually
for each atom $A$: two distinct atoms of the same positive mass
are disjoint. Finally $P=P Q$ acts by first taking the conditional
expectation on the atoms and then applying $g$. For $D\subseteq A$
and $E\subseteq gA$, rectangle convergence therefore gives precisely
the normalized independence law in the first part of this note.

The conclusion uses absolute continuity of the rectangle limit. The
class of singular, noncompact two-point laws remains outside this
argument.
