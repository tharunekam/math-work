# All quadratic rational reparametrizations of the moving 1, 4, 16 family

**Theorem.** Fix an indeterminate $u$ and the three Fermat multiples $(U_i,-L_i)=[i](u,-1)$ for $i=1,4,16$, with $U_i^3-L_i^3=u^3-1$. Let $u=\phi(s)$ be any degree-two rational map over $\mathbb Q$. There is no third finite rational-function column over $\mathbb Q(s)$ giving nine generically distinct roots alongside these six. This covers every quadratic branch pair and scalar twist admitting a rational parametrization. The theorem concerns a single moving six-root family; it leaves isolated rational specializations, other families and higher-degree parameter changes open.

## Three direct elliptic curves

Index the three entries of a column by $1,2,3$ in the order $1,4,16$. Put $A=L_4^3-L_1^3$, $B=L_{16}^3-L_1^3$. The candidate columns form the smooth projective curve
$$
 C:\quad j^3=h^3+Aw^3,\qquad k^3=h^3+Bw^3
$$
over $K=\mathbb Q(u)$. Its finite points have $w=1$. Over the algebraic closure the two distinct branch sets of the degree-three covers of the $k$-line, $h^3=k^3-B$ and $j^3=k^3-(B-A)$, show their fibre product is smooth and geometrically connected. Their points over $k=\infty$ are unramified.

For each pair take the Fermat twist $F_D:v^3-l^3=D$. Its smooth Weierstrass coordinates and its invariant ordinate ratio are
$$
 X=12D/(v-l),\quad Y=36D(v+l)/(v-l),\quad Y^2=X^3-432D^2.
$$
The two given columns supply points $L,U$ on every such twist. Their degrees as maps on the constant-curve cover $z^3=D$ equal $\deg (Y/D)=\deg(v/l)$: the top and bottom quotient maps to the ordinate and the parameter both have degree three. The ambient constant curve is $y^2=x^3-432$. Direct symbolic addition, characteristic-37 Cartier computation and finite saturation give

| Pair | Constant-cover polynomial degree | Degree Gram on $L,U$ | Possible saturation primes |
|---|---:|---:|---|
| $(1,4)$ | 42 | $15I_2$ | 2, 3, 5 |
| $(1,16)$ | 762 | $255I_2$ | 2, 3, 5, 17 |
| $(4,16)$ | 672 | $240I_2$ | 2, 3, 5 |

The polynomials are squarefree, of degree divisible by three and belong to $\mathbb Q[u^3]$. At 37 all retain full degree and squarefreeness. In each Cartier computation the Frobenius trace $a_{37}=11$ of the elliptic target occurs with multiplicity two in the cover, bounding the rational rank by two since the rational endomorphism ring of the constant curve is $\mathbb Z$. The basis and Frobenius argument are the same as in algebra4/function_field_audit.md, with $\lfloor kN/3\rfloor-2$ as the largest differential index for degree $N$. The Gram matrices give independence. Their doubled determinants bound the possible square of the saturation index. At each required prime a pair of independent mod-$\ell$ rows excludes division; axis_saturation.txt gives all curves, reductions, torsion generators and discrete logs. A torsion map on the cubic cover is constant at a deck-fixed flex. Of the three geometric fixed flexes $O,(0,\pm12\sqrt{-3})$ on the constant curve, only $O$ is rational. Thus $L,U$ are full bases, with no rational torsion. See axis_rank.gp, axis_gram.gp, axis_saturation.py and their transcripts.

## A bound independent of the quadratic branch pair

The weighted pivot, its two columns and the putative third point have ordinates $v,b_1,b_2,b'$, with $v=B/(B-A)$ and $D=v(1-v)$. Their degree-three constant cover $H$ has 1350 branch points, with $g(H)=1348$. Pull it back along $\mathbb P^1_s\to\mathbb P^1_u$. The normalization $H'$ is connected since a rational curve cannot dominate $H$. The double cover $H'\to H$ branches at most at the six geometric points lying over the two quadratic branch values. Hence $g(H')\le2698$. The pivot and first column both have map degree 1440 on $H'$. The divisor–Riemann–Hurwitz inequality in algebra4/function_field_audit.md applies because a genuine third column has cubic ordinate-difference ratio on the parameter line. It gives
$$
 d(b')\le4(2698-1)+3\cdot1440+1440=16548.
$$
The degree $d(b')$ equals the rational-function degree on the new parameter line. Each of $(j/h)^3,(k/h)^3,(k/j)^3$ is a product or quotient of a Möbius function of $b'$ and a Möbius function of $v$. The first two equal $b'/v$ and $(1-b')/(1-v)$. Each underlying root ratio therefore has degree at most $(16548+1440)/3=5996$.

For each direct Fermat point $R$ of the new column, let $T=R+R^\sigma$ be its trace from the quadratic function field. This gives an old $K$-point of the given pair curve. The two conjugate maps have equal degree on the appropriate pulled-back cubic cover, and the degree norm satisfies the triangle inequality on homomorphisms modulo translations. Thus the degree of their sum on that cover is at most $4\cdot5996$. An old map's degree doubles upon this pullback, so
$$
 d(T)\le11992.
$$
For the two projections $(1,16)$ and $(4,16)$ this leaves 145 and 149 lattice vectors, respectively. For traces $aL+bU$ and $cL+dU$ these are the integer points satisfying $255(a^2+b^2)\le11992$ and $240(c^2+d^2)\le11992$.

## Necessary simultaneous residues

Embed $C$ into the abelian surface $\mathcal A=F_B\times F_{B-A}$ by the two pairs $(h,k),(j,k)$. This is precisely the fibre product over their common projective $k$ coordinate and includes all nine points with $w=0$. A new quadratic column and its conjugate give a rational effective degree-two divisor of $C$. At every good reduction its trace in $\mathcal A$ must be the sum of the images of two rational columns, possibly equal, or the Frobenius sum of the image of one degree-at-most-two column. This remains valid at bad reduction of the quadratic parameter map: the closed point in the symmetric square specializes by properness, with multiplicity two permitted.

joint_traces.py enumerates $h$ in $\mathbb F_{p^2}$, all simultaneous cube roots $j,k$, and the nine infinity points; it includes $h,j,k=0$ whenever the equations permit. At infinity, if the two roots on an axis agree the elliptic point is $O$. Otherwise $(X,Y)=(0,36D(k+l)/(k-l))$. The traces of the same column are taken in both factors. The computed reductions retain 26 out of 21,605 trace pairs at 43; at 67 just twelve survive. Write $0,L,U,2L,2U,L+U$ separately in the bases of the two factors. The twelve are
$$
 (0,0),(L,L),(U,U),(L+U,L+U),
 \quad (2V,2V),(-V,-V),(2V,-V),(-V,2V)\quad(V=L,U).
$$
These candidates refer to old traces; by themselves they do not determine the new point. joint_traces109.txt and joint_survivors.tsv specify the residue calculations.

## The twelve intersections

For a prescribed trace $T$, the point of $C$ and its conjugate must lie in $C\cap(T-C)$ on $\mathcal A$. Both curves are divisors of numerical class $3F_1+3F_2$ since $C$ is the pullback of the diagonal in $\mathbb P^1\times\mathbb P^1$ under two degree-three maps. A proper intersection has degree 18. For $T=(0,0)$, inversion on the Fermat cubic interchanges the two signed coordinates and sends $(l,k)$ to $(-k,-l)$. A finite point in the intersection would give $h=j$, contrary to $A\ne0$. Only the boundary can occur here.

For each other trace, start with the 63 visible column points over $K(\omega)$: each of the two rows independently permits three cube roots of unity on each coordinate, and $w=0$ gives nine points after projective normalization. Their identities in each elliptic group are exact. On a pair curve, scaling $(l,k)\mapsto(\omega^\alpha l,\omega^\gamma k)$ sends a point $P$ to
$$
 \rho^{\alpha+\gamma}P+F_{\alpha-\gamma}.
$$
Here $\rho$ is the order-three endomorphism multiplying the invariant differential by $\omega$, and $F_e$ is the infinity flex with $l/k=\omega^e$. The formula follows from the pullback of $dk/l^2$ and the image of the origin $l/k=1$. The flexes form a subgroup with $F_e=eF_1$, and $\rho$ fixes all three. The two rational generators remain independent over the complex-multiplication ring: conjugation of any putative Eisenstein-integer relation, combined with the original relation, would give a nontrivial rational linear relation. Thus integer and flex coordinates determine the full identity table among these 63 sections. orbit_specialization.py uses pairs of Eisenstein coefficients and the flex index to enumerate all known partners.

At infinity the Gauss slope below means the limiting ratio of two nonzero leading coefficients. At an affine point $P=(h,j,k)$ with all three entries nonzero, take invariant tangent coordinates on the factors with differentials $dz_1=dk/h^2$ and $dz_2=dk/j^2$. The first derivative and the derivative of that slope along $z_1$ are
$$
 s_P=h^2/j^2,\qquad c_P=\frac{d s_P}{dz_1}=2A k^2h/j^5.
$$
The formula uses $h^3=k^3-B$, $j^3=k^3-(B-A)$; these equations extend the two invariant differentials up to a common constant. At a known pair $P+Q=T$, a difference in slopes implies transversal intersection. Equal slopes and $c_P+c_Q\ne0$ imply contact exactly two because the transformed second derivative is $-c_Q$. This is a second-order formal calculation valid in characteristic 43 by integration to order two. The infinity tangencies occur only in the separately handled zero-trace case at the selected fibres.

For each nonzero trace the final test enumerates **all** $C(\mathbb F_{43^2})$ at one of $u=4,5,9$, transforms its two elliptic images by $T-P$, and checks membership in the same $C(\mathbb F_{43^2})$. The embedding is injective, including at infinity. All solutions match the symbolic old sections and partners exactly. For every tangency the labels verify that the generic slopes coincide as rational functions (same seed row and equal relative phase $e_h-e_j$); the finite-field curvature sum is nonzero. Thus the total local length at each low-degree point matches the guaranteed horizontal multiplicity.

| Specified trace | $u$ modulo 43 | Transverse known points | Known points of contact 2 | Residual degree |
|---|---:|---:|---:|---:|
| $(-L,-L)$ | 4 | 6 | 6 | 0 |
| $(-L,2L)$ | 4 | 6 | 0 | 12 |
| $(-U,-U)$ | 4 | 6 | 6 | 0 |
| $(-U,2U)$ | 9 | 6 | 0 | 12 |
| $(U,U)$ | 4 | 6 | 0 | 12 |
| $(2U,-U)$ | 5 | 6 | 0 | 12 |
| $(2U,2U)$ | 4 | 0 | 3 | 12 |
| $(L,L)$ | 4 | 6 | 0 | 12 |
| $(L+U,L+U)$ | 4 | 6 | 0 | 12 |
| $(2L,-L)$ | 4 | 6 | 0 | 12 |
| $(2L,2L)$ | 4 | 0 | 3 | 12 |

## Specialization of the residual divisor

Embed $\mathbb Q(\omega)(u)$ into $\mathbb Q_{43}(t)$ via $u=u_0+43t$ and a choice of $\omega\in\mathbb Q_{43}$. Give this field the Gauss valuation with uniformizer 43. Its residue field is $\mathbb F_{43}(t)$, and the entire special fibre comes by constant extension from the tested model at $u_0$. Distinct known generic sections remain distinct under this injective parameter substitution. The curve and abelian surface are smooth proper over this valuation ring, and the two gaps and their difference are units.

A finite local contact order at a known point proves that the two curves on the tested geometric special fibre are distinct. Since $C$ is geometrically irreducible, the entire intersection there is finite. Restricting the translate $T-C$ to the smooth relative curve $C$ therefore gives an effective Cartier divisor $D_T$ whose special fibre is the tested intersection. Each known section is an effective Cartier divisor on $C$. Subtract them with the generic multiplicities established above. The residual is effective because the total space is regular and every codimension-one coefficient stays nonnegative. It is proper over the valuation ring. Restriction to the special fibre is allowed since the full intersection there is finite. All local intersection lengths at points of residue degree at most two have been spent on known section multiplicities. Thus the residual special fibre is a finite constant scheme with no point over $\mathbb F_{43^2}$.

If a degree-at-most-two generic residual point existed, its field after the substitution has degree at most two over $\mathbb Q_{43}(t)$. An extension of the Gauss valuation to that field has residue degree at most two, by the fundamental inequality for valuations. Properness would give a point of the residual special fibre over an extension of $\mathbb F_{43}(t)$ of degree at most two. For a finite constant scheme this requires a point over $\mathbb F_{43^2}$: the constant residue field of its closed point has degree at most two. This contradiction also excludes a new generic point specializing into an already counted double contact.

Every quadratic rational reparametrization gives a field contained in $\mathbb Q(s)$ with constant field $\mathbb Q$. A visible $\omega$-rotated column belongs to that field only if all its normalized coordinates are rational over $\mathbb Q(u)$. For an affine seed column this forces all three phases to be trivial. The boundary contributes no finite column. This proves the theorem.

## Replication

Run axis_rank.gp and axis_gram.gp in local PARI/GP, followed by axis_saturation.py. Run joint_traces.py with argument 109 and then orbit_specialization.py. The latter recomputes the exact symbolic pairs, the finite degree-two point census and its first- and second-order checks using intersection_local.py and old_orbits.py. The subsidiary anti_branch_audit.py independently verifies the full bounded-height anti-Cartier calculation of highrank_after6: every one of its 2,654 residue orbits and every one of the 1,732,817 primitive projective branch forms through height 80. A constant quadratic twist unramified at the chosen prime has trace one of the two signs tested; if it is ramified, inertia acts by minus the identity on the twisted anti-invariant Tate module, excluding a good elliptic quotient.
