# Density in a finite group table and separation of unit-circle centers

The incidence hypothesis is that three disjoint, injectively labelled sets in the real projective plane, indexed by a finite group $G$, satisfy $A_x,B_y,D_{xy}$ collinear on distinct designated lines for a set of at least $δ|G|^2$ cells. For each fixed $k≥2$ and $0<δ≤1$, the proposed full cyclic progression grid follows for sufficiently large $|G|$.

## Extraction review

Write the digit alphabet as pairs of integers from $0$ through $k-1$. Take $d=\mathrm{dhj}(k^2,δ)$. If some $h$ has order exceeding $(2k-2)d$, average the proposed word embedding over independent uniform translations $a,b$. Every fixed word maps to a uniform pair, so some translated inverse image has density at least $δ$. On a DHJ line the exponents on the two axes are $i_0+ti$ and $j_0+tj$, with the same $1≤t≤d$. The products are $a h^{i_0+j_0+t(i+j)} b$. The order of $h^t$ exceeds $2k-2$, giving exactly $2k-1$ distinct diagonals.

Otherwise every element order is at most the constant $M=(2k-2)d$. All primes dividing the group order are at most $M$. Consequently some Sylow subgroup $P$ becomes arbitrarily large as $|G|$ grows. A maximal abelian normal $U$ of a finite $p$-group $P$ is self-centralizing. Indeed if $C_P(U)/U$ is nontrivial, it meets the center of $P/U$ in a nonidentity coset $xU$. Then $\langle U,x\rangle$ is a larger abelian normal subgroup. Conjugation thus gives $|P|≤ |U| \,|\mathrm{Aut}(U)|$. Hence $|U|$ grows, and its elementary $p$-subgroup $U[p]$ has arbitrarily large rank, since $|U|≤M^{\dim U[p]}$. Only finitely many primes occur.

For $V=U[p]≅\mathbb F_p^s$, choose an $aV×Vb$ slice of density at least $δ$. Identify it with $(\mathbb F_p^2)^s$. Multidimensional DHJ, with combinatorial dimension three, gives three nonempty disjoint wildcard supports. Their indicator vectors span $K≅\mathbb F_p^3$, regardless of the supports' sizes modulo $p$. Writing the constant parts as $u_0,v_0$, every cell on the subnet is in the slice and its product label is $a(u_0+v_0+u+v)b$, for $u,v∈K$, with additive notation inside $V$.

The subnet labels are pairwise disjoint and each family has $p^3$ distinct elements. The projective line through two marked points is unique. A wrong $D_z$ on $A_uB_v$ would put the lines of the two distinct cells $(u,v)$ and $(u,z-u)$ on the same line. This is impossible already from distinctness of the lines within each row. A second $B$ on the line directly violates this row distinctness. A second $A_{u'}$ puts $D_{u'+v}$ on the same line, giving a wrong $D$. The Latin law also covers all lines determined by a $B,D$ or $A,D$ pair. Thus this is a dual 3-net realizing $K$. Extension from real to complex coordinates preserves mixed collinearities. The classification of Korchmáros, Nagy and Pace, Theorem 1.1, excludes $\mathbb F_p^3$ in characteristic zero including $p=2$. This rules out the bounded-order case.

[Polymath, Theorems 1.4 and 1.6](https://annals.math.princeton.edu/wp-content/uploads/annals-v175-n3-p06-p.pdf), [Korchmáros, Nagy and Pace, definition and Theorem 1.1](https://arxiv.org/pdf/1104.4439).

## Quantitative consequence for actual unit circles

Fix $K=\mathbb F_p^3$. In the compact product of unit spheres representing all labelled projective marks $u_i$ and all cell lines $v_{xy}$, let $F$ be the maximum of $|u_i·v_{xy}|$ for the three incidences prescribed at every cell. Let $S$ be the minimum of all $\lVert u_i×u_j\rVert$ for distinct marked labels and all $\lVert v_{xy}×v_{xy'}\rVert$ for distinct cells in the same row. Both functions are invariant under every representative sign change. At $F=0$, a positive $S$ would give exactly the prohibited dual 3-net by the preceding argument. Compactness alone gives a positive lower bound for $F$ if $S≥η>0$. Because $F,S$ are continuous semialgebraic functions on a compact semialgebraic domain, the Łojasiewicz inequality gives constants $C_p>0$, integer $N_p≥1$ with

$$
S^{N_p}≤ C_p F.
$$

[Michel Coste, *An Introduction to Semialgebraic Geometry*, Theorem 2.12](https://perso.univ-rennes1.fr/michel.coste/polyens/SAG.pdf).

Now suppose the three prescribed points of every cell of this finite table belong to a unit circle with center $c_0+rt_{xy}$, where $0<r≤1/2$ and $\lVert t_{xy}\rVert≤1$. For each mark $P$, put $w=P-c_0$ and $h=(\lVert w\rVert^2-1)/(2r)$. Use homogeneous point $(w,h)$ and line $(t_{xy},-1)$, each divided by its Euclidean norm. The equation $\lVert w-rt_{xy}\rVert=1$ gives

$$
w·t_{xy}-h=\frac r2\lVert t_{xy}\rVert^2.
$$

Every mark is used and hence $\lVert w\rVert≥1-r$. The normalized dots obey $F≤ r/[2(1-r)]≤ r$. It follows that the normalized marked configuration or a same-row pair of normalized centers has projective separation at most $(C_p r)^{1/N_p}$. The affine normalized center distance controls the projective distance from below, since

$$
\frac{\lVert(t,-1)×(t',-1)\rVert}{\lVert(t,-1)\rVert\lVert(t',-1)\rVert}≥ \tfrac12\lVert t-t'\rVert.
$$

Consequently, if all normalized marked separations exceed $(C_p r)^{1/N_p}$, two cells in one row have actual centers within $2 C_p^{1/N_p}r^{1+1/N_p}$ of one another. This conclusion is conditional on the complete group subnet. The constants are existential. The mark separation is projective after the stated common normalization. In particular, antipodal representatives determine the same projective mark.

For a reason both types of separation appear, put any fixed finite set of distinctly labelled points at distinct positions on one affine line, then perturb their perpendicular coordinates generically by $O(t)$. The marks stay uniformly separated for small $t$ and all joins between the first two families can be made distinct. Every chosen $D$ is within $O(t)$ of its designated join, while all joins converge to the common line. An arbitrary Latin table thus admits approximate incidences with uniformly separated marks alone. In the unrestricted Erdős problem, a dense family of rich unit circles has neither a supplied group labelling nor a guaranteed small-center table with separated lifts.

## A whole subgroup table concentrates at a smaller scale

The repeated-line argument also controls a full affine $p\times p$ table. At an exact zero of $F$, suppose all marks are distinct. By the classification there is a line $\ell$ repeated in some row. Let $I,J,T$ be all indices of the $A,B,D$ marks on $\ell$. The full table and uniqueness of the join through distinct marks give

$$
I+J\subset T,\qquad T-J\subset I,\qquad T-I\subset J .
$$

Choose $i_0\in I$ and $j_0\in J$ and translate these three sets by $-i_0,-j_0,-i_0-j_0$. The translated sets contain zero and satisfy the same inclusions. The three sets therefore agree and are closed under addition. Finiteness makes their common value a subgroup $W$ of $K$. A repeated row puts two distinct elements in $J$, so $W$ contains a one-dimensional subspace $U$. Every cell of $(i_0+U)\times(j_0+U)$ has precisely the same designated line $\ell$.

For arbitrary sphere representatives let $T_*$ be the minimum, over all $i_0,j_0$ and one-dimensional $U\le K$, of the largest projective line separation between **any two** cells of $(i_0+U)\times(j_0+U)$. These are finite extrema. The minimum of $T_*$ and the minimum marked separation is continuous and semialgebraic, and vanishes at every exact zero of $F$. Apply the same Łojasiewicz inequality, with possibly different constants $C'_p,N'_p$. In the unit-circle setting above, whenever all marked separations exceed $(C'_p r)^{1/N'_p}$, at least one such affine $p\times p$ table has actual center diameter at most

$$
2(C'_p)^{1/N'_p}r^{1+1/N'_p}.
$$

This improves a collision of two centers to simultaneous concentration of $p^2$ cells with their $p$ shared diagonal labels. The smaller block has group rank one, so iteration of this same rank-three obstruction would require further input.

## Collinearity of an elementary abelian group table in high rank

In fact, for $K=\mathbb F_p^d$ and $d\ge7$, **all marks lie on one line** in every exact projective realization with pairwise distinct marks, even if different cells may use the same line. For $p\ne3$, rank $d\ge3$ already suffices by Korchmáros and Nagy, Proposition 6.2. Their statement leaves the case $p=3$ open at arbitrary rank. The following counting argument treats every prime in rank at least seven.

Assume the marks do not all lie on one line. This is a group-labelled light dual multinet. Let $\ell$ have maximum mixed-line length, the number of first-family marks on it. Its three index slices are cosets of a common subgroup as proved above. Translate the labels so these three slices become that subgroup. Lemma 4.1(iv) of Korchmáros and Nagy then gives that the subgroup is cyclic in characteristic zero. Therefore the maximum mixed-line length is at most $p$. Every mixed line's subgroup $W$ has dimension at most one. For cells $(x,y)$ denote its subgroup by $W_{xy}$.

Independently sample a uniform three-dimensional subspace $V\le K$ and uniform $a,b\in K$. Restrict to $(a+V)\times(b+V)$. This exact table is labelled by $\mathbb F_p^3$ with pairwise distinct marks, so by the rank-three argument it contains a full rank-one affine subsquare on a line. All of the $p^2$ cells of that block have $W_{xy}\cap V\ne0$. A uniformly sampled cell of the $p^6$-cell restriction therefore has this event with probability at least $p^{-4}$. Unconditionally, the sampled cell is uniform on $K^2$ and independent of $V$, by translating the independent uniform $a,b$. For each fixed nonzero one-dimensional $W_{xy}$, the probability of containment in $V$ is

$$
\frac{p^3-1}{p^d-1},
$$

by transitivity on nonzero vectors. For trivial $W_{xy}$ the probability is zero. When $d\ge7$, the displayed ratio is strictly smaller than $p^{-4}$, since $p^d-1>p^4(p^3-1)$. This contradiction proves collinearity. Each cell line is consequently the single common line.

[Korchmáros and Nagy, *Group-labeled light dual multinets in the projective plane*, Lemmas 2.2 and 4.1(iv), Proposition 6.2](https://arxiv.org/pdf/1710.00172).

An independent consequence of the counting step, before using the maximal-line theorem, is that some subgroup $W$ must have rank at least $\max(1,d-6)$. Indeed for rank $s$, the union bound on its one-dimensional subspaces bounds the probability of intersection by $(p^2+p+1)(p^s-1)/(p^d-1)$. If $s\le d-7$ everywhere, this is at most $(p^2+p+1)p^{-7}<p^{-4}$.

## Local rigidity at every common-circle configuration without antipodal pairs

Fix $K=\mathbb F_p^d$ with $d\ge7$, or $d\ge3$ for $p\ne3$. Fix $3|K|$ distinct marked points on a unit circle, with no antipodal pair. There is an open neighborhood of this marked configuration in which, whenever each of the $|K|^2$ triples $(A_x,B_y,D_{x+y})$ lies on a unit circle, **all those circles are the same**.

For a quantitative version use $S_{\rm all}$ equal to the minimum of the minimum projective mark separation and the projective diameter of **all** cell lines. The preceding exact theorem gives $F=0\Rightarrow S_{\rm all}=0$. Compact semialgebraic Łojasiewicz again gives $S_{\rm all}^{N}\le C F$, now with constants depending on $p,d$.

To prove the local statement, suppose a sequence approaching the fixed configuration has splitting circle centers. All prescribed triples initially consist of distinct noncollinear points. Their circumcenters vary continuously and converge to the original unit-circle center. Let $r>0$ be the full center diameter in each configuration and take $c_0$ to be one center. Then $r\to0$ and $\max_{i,j}\lVert t_i-t_j\rVert=1$, giving the normalized projective line diameter at least $1/2$. The projected mark vectors $(w,h)$ have $\lVert w\rVert\le1+r$ and $|h|\le1+r/2$, because each mark lies on one of the circles. For distinct labels the determinants of their $w$ directions converge to nonzero numbers, by the absence of antipodal pairs and distinctness of the original points. Since $\lVert(w,h)\times(w',h')\rVert\ge|\det(w,w')|$, normalization preserves a positive lower bound for all marked projective separations. Thus $S_{\rm all}$ is bounded away from zero, contradicting $S_{\rm all}^N\le C r$. All circles must coincide in some neighborhood.

In the bounded-element-order regime of the extraction argument, take MDHJ dimension seven instead of three. This gives local rigidity for at least one complete subnet of a dense, finite-group-labelled unit-circle table near any fixed common-circle configuration with distinct nonantipodal marks. General dense rich-circle configurations supply neither the group labelling nor this local position. The theorem above is an ordinary mathematical deduction from the cited incidence theorems. Its Lean formalization and the global forcing step remain open.

## Smaller table over the real field

Over $\mathbb R$, rank four suffices for the exceptional prime $3$. For this argument a real dual 3-net realizing $\mathbb F_3^2$ is impossible. Indeed, Korchmáros–Nagy–Pace give algebraicity, with a unique associated plane cubic, for an ordinary group net of this type. Uniqueness and reality of all marks make the cubic invariant under complex conjugation. The reducible cases in characteristic zero admit only cyclic groups. For an irreducible singular cubic the smooth group over $\mathbb C$ is additive or multiplicative, neither of which contains $\mathbb F_3^2$. For a smooth cubic their Proposition 4.1 identifies the group with the subgroup of differences $[A_x-A_0]$ in its Jacobian. All these differences are real points of its real elliptic Jacobian. Its real 3-torsion cannot contain $\mathbb F_3^2$, since a basis would give a real primitive cube root of unity by the nondegenerate, Galois-equivariant Weil pairing.

Now sample $V$ of dimension two instead of three in the preceding counting proof, for $p=3$. The absence of an ordinary real rank-two net forces a rank-one affine block whose $p^2$ cells have nontrivial intersection $W_{xy}\cap V$. This time the lower bound is $p^{-2}$. If all mixed-line subgroups have rank at most one, the upper bound is $(p^2-1)/(p^d-1)$, strictly less than $p^{-2}$ when $d\ge4$. Thus every real rank-four table lies on one line, giving the same local unit-circle rigidity with $3\cdot 3^4=243$ marked points for this prime. For the other primes Proposition 6.2 already gives rank three. Uniformly in the prime, MDHJ dimension four now suffices for the real bounded-order application.

[Korchmáros–Nagy–Pace, §4 and Proposition 4.1](https://arxiv.org/pdf/1104.4439), [Korchmáros–Nagy, introduction and Lemma 4.1](https://arxiv.org/pdf/1710.00172), [J. F. Voloch, notes on elliptic curves, Weil pairing and real 3-torsion](https://web.ma.utexas.edu/users/voloch/Preprints/ellnotesall.pdf).

## An exact splitting at antipodal reference marks

The conclusion that all circles coincide can fail at reference configurations with antipodal pairs, even for arbitrarily large finite groups. Choose a row $x_0$. Choose a family $B_y$ on the unit circle $C$ centered at the origin with no two antipodal. Take $D_{x_0+y}=-B_y$ for every $y$. Place all $A_x$ on $C$ so that all marked positions are distinct. Write $P_0=A_{x_0}$.

Move $P_0$ to $P_t=(1+t)P_0$ for small positive $t$, leaving the other $A$ and all $B$ fixed. Put $v_y(t)=P_t-B_y$. At $t=0$, the unit circles centered at $0$ and $v_y(0)$ meet at the two distinct points $-B_y$ and $P_0$. Indeed $0<\lVert v_y(0)\rVert<2$. The intersection formula

$$
\frac{v_y(t)}2 \ \mathbin{\pm}\
\sqrt{1-\frac{\lVert v_y(t)\rVert^2}{4}}\,
\frac{Jv_y(t)}{\lVert v_y(t)\rVert},
$$

where $J$ turns a vector by $90$ degrees, gives a continuous choice $D_{x_0+y}(t)$ tending to $-B_y$. All new $D$ lie on $C$, and distinctness of the finite marked set persists. The unit circle centered at $B_y+D_{x_0+y}(t)$ passes through $B_y$ and $D_{x_0+y}(t)$, since these points have norm one. It also passes through $P_t$ by the second intersection constraint. This circle differs from $C$ because $P_t$ lies outside $C$. Every other row still admits $C$ at every cell. This yields exact nontrivial splittings arbitrarily close to the original common circle. The many repeated circles in this example preclude any inference of quadratically many distinct rich circles.

## A coincident subnet when the original marks may include antipodes

The distinct-circle obstruction survives even in the presence of antipodes. Let $N=p^d$, let $t=3$ for $p\ne3$ and $t=4$ for $p=3$, and suppose $d\ge2t+1$. In any initial common-circle placement of the $3N$ distinct marks, antipodal pairs form a matching of size at most $3N/2$. Sample a uniform $t$-dimensional $V\le K$ and uniform independent $a,b\in K$. A fixed pair of marks from different families both occur in $(a+V,b+V,a+b+V)$ with probability $(p^t/N)^2$, by pairwise independence of $a,b,a+b$ given $V$. For two distinct marks of one family this probability is $(p^t/N)(p^t-1)/(N-1)\le(p^t/N)^2$. Therefore the expected number of antipodal pairs in the subnet is at most $3p^{2t}/(2N)<1$. Fix a subnet with no antipodal pairs.

Local rigidity on that subnet gives a neighborhood of the original configuration in which at least its $p^{2t}$ designated circles coincide. Consequently a full table with pairwise distinct designated circles cannot occur there. The bounded-element-order extraction from a dense table can take MDHJ dimension nine and then apply this thinning, with no antipodality hypothesis on the ambient reference placement. The open neighborhood can depend on the placement, the selected group, and the density. If the dense set of used cells is allowed to vary for a fixed finite group and placement, take the finite intersection of the neighborhoods supplied for each possible dense cell set.
