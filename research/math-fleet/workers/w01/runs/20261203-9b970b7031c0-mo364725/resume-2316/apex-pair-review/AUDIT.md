# Independent review of the prescribed-apex two-prime theorem

The two-field cut theorem, the prescribed-apex completion, and the Alexander dual applications follow under the hypotheses in the reviewed notes. In dimension three, any prescribed original vertex works for any prescribed pair of prime fields. Independently of the choice of apex, every pair works when the number of vertices is four more than the dimension. In either occurrence of degree three for the relative or dual boundary, the estimates cover every pair except possibly 2 and 3. The extension may depend on the pair. Integral completion of the original problem remains open.

The frozen inputs are `PRESCRIBED-APEX-PRIME-PAIRS.md` at SHA-256 `a8789569474fb46f2f68fddb6041e74a85d3925cdcb3fae7b644f9498d29e0f5` and `APEX-MATROID-OBSTRUCTIONS.md` at `9d2c6291bc1fe3b0a935b8d6642ac5be60e65fd599047c1d3f3e3a5faf41c33e`.

## The integral cut and its reduction

Use free integral chains. Set $L=\operatorname{im}E$ and let $L_R,L_B$ be the integral spans of the two color classes. Write $I=L_R\cap L_B$, $H=L\cap(I\otimes\mathbb Q)$, and $h=\operatorname{rank}I$. Saturating $I$ gives $H$. Primitivity gives split injections of $H$ into $L$ and of $L$ into the displayed row lattice. Consequently the rank over a prime field of the columns generating $I$ can be computed directly from their displayed coordinates.

Every column of $C=E\pi_RQ$ is in $I$, because the blue and red parts of each column of $Q$ have opposite images. Conversely choose integral expressions $Ex_R=Ex_B=y$ for $y\in I$. Their difference is an integral combination $Qz$, hence $y=Cz$. This proves the integral image identity, including cuts with $h=0$.

If the rational red and blue ranks are $a,b$ and $L$ has rank $d$, then $a+b-d=h$. Smith normal form gives the red rank loss at $p$ as the dimension of $(L/L_R)[p]$. The isomorphism $L/L_R\simeq L_B/I$ sends a torsion class into $H/I$, since an integer multiple of its representative lies in $I$. The injection of its $p$-torsion into $(H/I)[p]$ bounds this loss by $h-r_p$, where $r_p=\operatorname{rank}_{\mathbb F_p}C$. The blue rank loss at $q$ is at most $h-r_q$. Both entire represented matroids have rank $d$, since their columns generate $L$ over the integers and $L$ is primitive. A failed Edmonds cut has red rank at $p$ plus blue rank at $q$ strictly below $d$. Thus $r_p+r_q<h$, which already excludes $h=0$.

In Smith form the product of the $h$ nonzero factors divides every maximal minor of $C$. At least $h-r_p$ factors are divisible by $p$ and at least $h-r_q$ by $q$. Select any nonzero maximal minor. This supplies the required simultaneous divisor even when some invariant factors have both prime divisors.

## The two incidence bounds

For a $(j+1)$-simplex, a displayed ridge lies in exactly two facets of that simplex. If the ridge survives in relative chains then both facets survive. The two products of boundary signs at the ridge are opposite. The interface entry is zero unless their colors differ, when it is a signed unit. Pairs of distinct facets correspond bijectively to ridges of this simplex. An arbitrary coloring of its missing facets gives a bipartition with at most $t=\lfloor(j+2)^2/4\rfloor$ crossing pairs. The squared column norm consequently is at most $t$, and the selected maximal minor has magnitude at most $t^{h/2}$.

Two distinct upper simplices containing the same two distinct displayed ridges must have a common facet. Indeed their intersection has at least $j+1$ vertices from the union of the two ridge sets and at most $j+1$ from distinctness of the upper simplices. This facet survives because it contains a surviving ridge. At every common nonzero row, take the red expression if that facet is red and the negative blue expression if it is blue. In both columns, only this facet contributes there. Across all common nonzero rows, the sign ratio is therefore the ratio of the two incidences on the single shared facet. Every fully nonzero two-by-two square has determinant zero. Every other such square has determinant $0$ or $\pm1$.

Pick $h$ independent rational rows and restrict them to columns spanning the full mod-$p$ column space. The restrictions are nonzero and pairwise projectively distinct. A linear dependence of two row restrictions over the field extends to a dependence on all columns. For odd $p$, their common nonzero entry forces scalar $1$ or $-1$, and the signs $0,1,-1$ stay distinct after reduction. For $p=2$, equality of the reduced rows means equality of supports. Comparison to one common pivot and vanishing of every fully nonzero two-by-two square make the original signs proportional on that support. Both cases would contradict rational independence. At most $r_p$ restricted rows can therefore have weight one. Counting nonzeros gives $2h-r_p\le t r_p$.

In a failed cut $h-r_q\ge r_p+1$, so the maximal determinant has magnitude at least
$$
p^{h-r_p}q^{r_p+1}
= q p^h(q/p)^{r_p}
\ge q\bigl[p(q/p)^{2/(t+1)}\bigr]^h.
$$
The factor $q>1$ excludes equality with Hadamard even at threshold. The weaker hypothesis $p\ge\sqrt t$ also suffices immediately because the divisor has total exponent at least $h+1$. Thus every cut passes in both stated regimes and two-matroid intersection gives one common basis. For $j=2$, $t=4$. For $j=3$, $t=6$ and $625/16=(5/2)^4>2187/128=(3/2)^7$, which verifies the smallest additional prime pair.

## Deletion, link, and the field lift

Give the full simplex $\Delta$ and the complex $X$ their common vertex set. Write $A=\mathrm{del}_X(v)$ and $J=\mathrm{link}_X(v)$. The pair chain complex $C(A,J)$ identifies with $C(X,\mathrm{star}_X(v))$ on the surviving simplices with their original incidences. The star is a nonempty cone and $X$ is integral-acyclic. The homology exact sequence makes the relative complex exact. Thus the image of its $E=\partial_{n-1}$ is the kernel of the next map, a primitive sublattice of its free chain group, and $Q=\partial_n$ generates the whole integral kernel of $E$.

Let $P$ retain the missing $(n-1)$-face coordinates. One can justify reduction modulo any prime explicitly. The lattice $PZ_{n-1}(\Delta)$ is the relative cycle lattice in $C_{n-1}(\Delta,X)$. In fact any relative cycle lifts to a chain with boundary an old cycle, which can be filled in $X$. This lattice is primitive, and the kernel of $P$ on ambient cycles is $Z_{n-1}(X)$, freely generated by the mandatory top boundaries. These sequences split integrally where their quotients are free. Equivalently one can run the same lifting argument over each field using the acyclicity of $X$ there.

Ambient cycles have a basis consisting of boundaries of $v*R$ for all $n$-sets $R$ avoiding $v$. Coning the identity on cycles proves generation, and the coordinate on $R$ proves independence. Missing $R$ not containing $v$ occur in exactly one such column and force it into a cone-only basis. Those columns split a free summand by their distinct unit coordinates. After removing them, the columns for old $R$ have no coordinates in these forced rows. Columns with $R\in J$ vanish, while all remaining entries on a missing row $v*S$ are the incidences of $S$ in $R$, up to sign. They give $E$ in the same chart over both fields.

Choose the common residual basis, adjoin its top cones and all forced cones, and include the complete $(n-1)$-skeleton. Selected and mandatory boundaries now give a basis of all $(n-1)$-cycles over each field, killing homology in degrees $n-1$ and $n$. The simplex skeleton is exact below degree $n-1$. Every new top simplex contains $v$. Missing lower faces cause no difficulty in the relative-cycle lift. No preliminary graph expansion is required.

The separate conditional integral criteria in the apex note use a previously established ternary-matrix theorem and a computer census through order seven. The component reduction preserves the hypotheses of that matrix theorem: each surviving upper boundary splits into signed minimal supports on the connected components of its facet adjacency graph, with every partial coordinate sum bounded by one. Projecting the full kernel onto a matroid component gives its integral kernel, since component spans form a rational direct sum. In the corank argument, the coordinate quotient on the complement of a rational basis is $L_I/\mathbb Z E_B$, so the lattice index really does multiply the selected complementary determinant. These conditional side results are independent of the prime-pair proof. This review checked their use of the preceding results and did not recompute the seven-order census or reprove the ternary representation theorem.

## Actual Alexander duals

For the absolute tree construction use augmented chains of $K$. Exactness over the integers implies exactness over either field because the boundary images and the quotients by the kernels are free. Keep the full lower skeleton of $K$, choose a common basis of its $j$-boundaries, and omit higher faces. This gives a $j$-dimensional truncation acyclic over both fields. If $K$ has dimension below $j$, the spanning-tree assertion uses the usual empty-basis convention and this truncation has smaller dimension.

For $K=X^*$ on $m$ original vertices and $j=m-n-2\ge1$, complementing faces reverses inclusions. On augmented chains the signed complement identifies a relative simplex chain in $C_i(\Delta,X)$ with a dual cochain in degree $m-i-2$ of $K$, giving the usual degree shift in Alexander duality. Applying duality to $K$ and using $K^*=X$ and integral cohomology vanishing of $X$ proves integral acyclicity of $K$. Every subset of size at most $j$ is in $K$, because its complement has size at least $n+2$. The spanning tree $T\subseteq K$ retains these subsets and has no face of size at least $j+2$.

Set $Y=T^*$ on that same ground set. Then $X\subseteq Y$. Each set of size at most $n$ has complement of size at least $j+2$, so it belongs to $Y$. Each set of size at least $n+2$ has complement of size at most $j$, so it cannot belong to $Y$. Its dimension is exactly $n$ because it contains $X$. Duality over each field transfers acyclicity from $T$ to $Y$. Substituting $m=n+4$ and $m=n+5$ gives $j=2,3$ respectively. This construction imposes no apex restriction on $Y$; the independently proved prescribed-apex conclusion uses $j=n-1$.

## Independent finite evidence

The script `verify.py` constructs and multiplies genuine oriented boundaries. For two upper simplices with a common facet it exhausts every red, blue, or omitted assignment to their distinct facets in degrees 1, 2 and 3. The 22,113 assignments give column squared norms bounded by 2, 4 and 6 respectively. All 1,028 fully nonzero two-by-two squares have determinant zero.

A cone over the six-vertex triangulation of the real projective plane gives a torsion regression. Taking its base triangles red gives ten nonzero interface Smith factors, nine ones and a two. In characteristic two the red and interface ranks both drop from ten to nine, and the full rank remains fifteen.

For six stacked-ball examples in dimensions two through four the script explicitly constructs a completion at each of the 45 possible example-apex choices. It separately constructs each example's actual dual $K$, a common spanning tree $T$, and its dual $Y$. Direct augmented boundary-rank calculations verify the reduced homology over both specified fields in every output. The finite checks supplement the proof. No Lean or catalog submission check was run for this packet.
