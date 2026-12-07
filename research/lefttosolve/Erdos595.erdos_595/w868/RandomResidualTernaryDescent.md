# Removing synchronized residual ranks in random-forcing descent

**Status.** Written conditional theorem in ZFC. It strengthens the random case of `ResidualSupportColourDescent.md` at `beea29fdff1b302847735fccda9ffb48aab01e0a`. It has not been formalized in Lean. The construction of an Erdős 595 witness remains open.

## Theorem

Use the fair-coin product probability algebra on a ground coordinate set $I=J\sqcup L$. A positive condition $p$ forces a graph $G$ on a ground set $V$ to be $K_4$-free and to have no countable cover by triangle-free edge sets. For a pair $e=\{u,v\}$, write $B_e=p\wedge\|e\in E(G)\|$. Suppose $B_e$ is supported on $T_e\cup R_e$, where $T_e=S_u\cup S_v\subseteq J$, $R_e\subseteq L$, and the vertex and residual supports are countable ground sets.

Let $P$ be the ground graph of pairs with $B_e\ne0$. For a possible edge $e$, let $W_e\subseteq R_e$ consist of coordinates of $R_e$ that also belong to $R_f$ for a different edge $f$ of a common four-clique in $P$. Suppose there is a ground map $h:L\to2^{\mathbb N}$ injective on each $W_e$. Equivalently, the graph joining distinct coordinates that occur together in a $W_e$ has chromatic number at most the ground continuum.

There are countably many graph names $H_t$ in the $J$-coordinate algebra with the following properties:

1. Each $H_t$ is forced $K_4$-free, and its edge value at $e$ is supported on $T_e$.
2. In the full product, $p$ forces every edge of $G$ to belong to some $H_t$.
3. A nonzero $J$-condition forces one $H_t$ to have no countable triangle-free edge cover.

**No synchronization, rank, or restriction on intersections is imposed on the residual sets $W_e$.** The theorem gives a ground witness whenever the resulting vertex-supported $J$-name satisfies a known descent criterion, for example the vertex synchronization of `RandomLocalDescent.md` or the global linkedness criterion of `ForcingReflection.md`. This last descent is a separate obligation.

## Project away the private coordinates

For each possible $e$, put $D_e=R_e\setminus W_e$. Fix a Borel representative of $B_e$ on its countable support. On $T_e\cup W_e$, define $B'_e$ to be the event that the section in $D_e$ has strictly positive measure. This is measurable, and $B_e\le B'_e$ modulo null sets.

In a quartet of $P$, the six $D_e$ are pairwise disjoint and each is disjoint from all the other edge supports. Conditional on the coordinates in the union of the $T_e\cup W_e$, the measure of the intersection of the six original events is the product of their six section measures. A positive-measure meet of the $B'_e$ would make that product positive on a positive-measure set. Integration would then give a positive meet of the $B_e$, contrary to $p$'s four-clique exclusion. Thus the six $B'_e$ have zero meet.

## Countably many residual labels

For every $d\in\mathbb N$ and every map $a:2^d\to\{0,1,*\}$, use the global label function
$$
 \theta_{d,a}(i)=a(h(i)\!\upharpoonright d).
$$
There are countably many such functions. Any map from a finite subset of one $W_e$ to $\{0,1,*\}$ extends to some $\theta_{d,a}$: choose $d$ so the finitely many distinct $h$-values have distinct length-$d$ prefixes. An assignment across several different $W_e$'s need not extend.

For a possible edge, take a Borel representative of $B'_e$. For base $x\in2^{T_e}$ let $A_x\subseteq2^{W_e}$ be its residual section. For $m\in\mathbb N$ put $\delta_m=2^{-6m}/48$. Define a base event $U_{e,m,\theta}$ by requiring finite witnesses of the following form:

- A finite partial binary assignment $f$ on $W_e$ has exactly $m$ coordinates and agrees with $\theta$ there. Its cylinder satisfies $\mu(A_x\mid[f])>11/12$.
- A clopen event $D$ depends on a finite set $E\subseteq W_e\setminus\operatorname{dom}(f)$, all of whose coordinates have label $*$ under $\theta$. With $Q=[f]\cap D$,
  $$
  \mu\big((A_x\cap[f])\mathbin{\triangle}Q\big)<\delta_m.
  $$

For an impossible edge set $U_{e,m,\theta}=0$. On each countable $W_e$ there are countably many candidate $(f,E,D)$. For any fixed candidate the section measures in the two inequalities are measurable functions of $x$ by Fubini. Their countable existential union therefore defines an event in the $T_e$-algebra. Replacing a representative changes these events only on a null set of base points.

If $\mu(A_x)>0$, there is a finite cylinder $[f]$ with conditional probability greater than $11/12$, by finite-coordinate density. Having fixed $f$, approximate $A_x\cap[f]$ in measure within $\delta_m$ by a clopen subset of $[f]$. Such an approximant has form $[f]\cap D$: freeze the coordinates of $f$ in a finite-coordinate Boolean formula for it to get the clopen event $D$ on the remaining coordinates. Choose a ternary label assigning the bits of $f$ and marking this finite remaining support by $*$. Thus every positive residual section gives at least one layer. Fubini and the private projection give
$$
 B_e\le B'_e\le \bigvee_{m,\theta} U_{e,m,\theta}.
$$
The countable join is a per-edge Boolean inequality; no common conull set indexed by all edges is required.

## Why a layer excludes each four-clique

Fix $m,\theta$ and four vertices spanning a clique of $P$, and take the union $T$ of its vertex supports. At a base point $x\in2^T$ lying in all six $U$-events, choose six witnesses $(f_i,E_i,D_i)$. Read their sections in the common product over the union of the six $W_e$; coordinate pullback preserves all the measured inequalities.

The union $g=\bigcup_i f_i$ is a binary function: all six assignments agree with the one global $\theta$. Write $s=|\operatorname{dom}g|\le6m$. Every $E_i$ has label $*$, whereas the coordinates fixed by $g$ have binary labels. Independence of the two coordinate sets gives
$$
 \mu(Q_i\mid[g])=\mu(D_i)=\mu(Q_i\mid[f_i]).
$$
The absolute approximation error $<\delta_m$, restricted to $[f_i]$ and then to its subcylinder $[g]$, yields
$$
 \mu(A_i\mid[g])
 \;\ge\;\mu(A_i\mid[f_i])-\delta_m2^m-\delta_m2^s
 \;>\;11/12-2/48=7/8.
$$
All six complements have conditional measure less than $1/8$. The union bound gives the intersection conditional measure greater than $1/4$ on $[g]$. Since $\mu([g])\ge2^{-6m}$, the unconditional measure of the six-section intersection at $x$ is greater than $2^{-6m}/4$. This lower bound is uniform over all possible choices of witnesses; measurable selection of them is unnecessary.

If the intersection of the six base events had positive measure, Fubini would give positive measure to the meet of the six $B'_e$, which was proved impossible. Quartets containing impossible pairs cannot occur in a layer either. The $J$-graph $H_{m,\theta}$ with these $U$-edge values is consequently forced $K_4$-free.

## Ramsey transfer and scope

Let $b$ be the least element of the complete $J$-subalgebra above $p$. If no nonzero $J$-condition below $b$ forced any layer to resist countable triangle-free covers, Boolean negation would make $b$ force that every layer has such a cover. Choice in this intermediate extension supplies the countable sequence of covers. In a full extension containing $p$, each fixed cover still covers the same layer and has no triangles: witnesses to failure are finite tuples of the same ground vertices. By the per-edge Boolean inequalities the countably many layers cover $G$ there. Restrict their covers to $G$ and enumerate the countable set of pairs of indices. This contradicts $p$. Hence some nonzero $J$-condition forces one of the layers to have the required Ramsey property.

The three-label trick and the two distinct scales of approximation adapt the proof of Dow and Steprāns, [*The σ-Linkedness of the Measure Algebra*, Theorem 2.1](https://doi.org/10.4153/CMB-1994-007-7), especially their preceding Definition 2.1 and Lemma 2.2 ([primary PDF, pp. 43–44](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/0C1F8456C5441CEE76B2304FAC4EC541/S0008439500014132a.pdf/the-s-linkedness-of-the-measure-algebra.pdf#page=2)). Their theorem establishes countable finite-linkedness of the product measure algebra on at most continuum many coordinates. Here the base-section tests are measurable and their finite witnesses live in individual $W_e$'s. One can therefore use the same countable labels on an arbitrary $L$ when $h$ is injective on each $W_e$, with no requirement that $h$ be globally injective or injective on a union of several $W_e$'s.

The approximation is not a claim that density along a growing sequence of cylinders has an exponential rate. The first cylinder needs only fixed density $>11/12$. Its size determines the accuracy for a *second*, arbitrarily large finite clopen approximation. Marking that approximation's extra coordinates separately prevents any other center in the layer from conditioning them. This is why the exponential-rate counterexample does not apply.
