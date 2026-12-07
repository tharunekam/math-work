# Ground descent for vertex-local random graph names

**Theorem (written in ZFC).** Let $I$ be any ground set, and let $\mathbb B_I$ be the product fair-coin probability algebra on $2^I$. Suppose a nonzero $p\in\mathbb B_I$ forces a $K_4$-free graph $G$ on a ground set $V$ with no countable triangle-free edge cover. For each distinct $u,v\in V$, put $B_{uv}=p\wedge\|\{u,v\}\in E(G)\|$. Assume there are countable ground sets $S_v\subseteq I$ such that $B_{uv}$ belongs to the coordinate algebra on $S_u\cup S_v$. Then the ground model has a $K_4$-free graph with no countable triangle-free edge cover.

The $S_v$ need not have coherent ranks or synchronized enumerations. There is no size bound on $I$ and no ground-model colouring hypothesis on the coordinates. This strengthens the vertex-local criterion in [RandomLocalDescent.md](RandomLocalDescent.md). The support hypothesis is substantive: a general name has countable supports for individual edge values, which need not be accounted for by countable sets attached to their endpoints. No name with the required Ramsey property is constructed here, so Erdős 595 remains open. The forcing theorem in this note is not Lean-verified.

## A ground graph of finite labels

In the ground model choose increasing finite sets $F_v(k)$ exhausting $S_v$, independently for each vertex. Use labels from $\{0,1,*\}$. A label $*$ reserves a coordinate for a second, fine approximation; a binary label fixes a bit in a density cylinder.

For each $k,m\in\mathbb N$ make a graph on pairs $(v,t)$ with $t:F_v(k)\to\{0,1,*\}$. Distinct first coordinates $u,v$ form an edge with labels $t_u,t_v$ exactly when these agree on their common domain and satisfy the following test. Put $t=t_u\cup t_v$, let $f$ be the binary part of $t$, and let $E$ be its set of star-labelled coordinates. Require:

1. $|\operatorname{dom}f|=m$ and $\mu(B_{uv}\mid[f])>11/12$.
2. Some clopen event $D$ on the finite coordinates $E$ satisfies, with $Q=[f]\cap D$,
   $$
   \mu\big((B_{uv}\cap[f])\mathbin{\triangle}Q\big)<\delta_m,
   \qquad \delta_m=2^{-6m}/48.
   $$

Here a set depending on a subset of $E$ also counts as an event on $E$. Take $H$ to be the disjoint union of the graphs indexed by $(k,m)$. Its vertices, finite labels, and edge tests are all ground objects; the graph uses the individual Boolean values $B_{uv}$, not an interpretation of the name in an extension.

## Four labels cannot form a clique

In a hypothetical clique, four labels agree pairwise and their finite union is therefore one ternary function. Let $g$ be its binary part. The six pair-centers $f_e$ have union $g$, so $s=|\operatorname{dom}g|\le6m$. Every approximating event $D_e$ is supported on star coordinates, disjoint from $\operatorname{dom}g$. Independence gives
$$
\mu(Q_e\mid[g])=\mu(D_e)=\mu(Q_e\mid[f_e]).
$$
Conditioning the absolute approximation error on the cylinder $[f_e]$ costs at most a factor $2^m$; conditioning it on the smaller cylinder $[g]\subseteq[f_e]$ costs at most $2^s$. Consequently
$$
\mu(B_e\mid[g])
 \ge \mu(B_e\mid[f_e])-\delta_m2^m-\delta_m2^s
 > 11/12-2/48=7/8.
$$
By the union bound, the six $B_e$ have joint conditional probability greater than $1/4$ on the positive cylinder $[g]$. But their Boolean meet is zero, because $p$ forces $K_4$-freeness. This contradiction shows that $H$ is $K_4$-free. This is the two-scale estimate of [RandomResidualTernaryDescent.md](RandomResidualTernaryDescent.md), adapted from [Dow and Steprāns, Definition 2.1, Lemma 2.2 and Theorem 2.1](https://doi.org/10.4153/CMB-1994-007-7).

## Countable selectors in the same forcing extension

Write $r:I\to2$ for the canonical assignment added by the product random forcing. **In this very extension**, there is an injection $h:I\to 2^{\mathbb N}$. For finite $I$ choose a ground injection. For infinite $I$, choose a ground injection $b:I\times\mathbb N\to I$ and set $h(i)(n)=r(b(i,n))$. For each fixed ground $i\ne j$, the Boolean value that the first $l$ bits of $h(i)$ and $h(j)$ agree has measure $2^{-l}$, so their equality has Boolean value zero. Therefore the top condition forces injectivity: the bounded quantifiers range over the ground set, and the meet of the pairwise truth values one is one. This uses no additional forcing that might change the countable-cover property of $G$. Compare [Gitik and Golshani, *Adding a lot of random reals by adding a few*, §2](https://www.math.tau.ac.il/~gitik/Adding%20a%20lot%20of%20random%20reals%20by%20adding%20a%20few.pdf#page=2).

For each $d\in\mathbb N$ and each map $a:2^d\to\{0,1,*\}$ form $\theta(i)=a(h(i)\!\upharpoonright d)$. Enumerate this countable family as $(\theta_n)$. Every ternary assignment on a finite subset of $I$ extends to some $\theta_n$, since sufficiently long prefixes separate its finitely many $h$-values. The full maps $\theta_n$ can be new. Their restrictions to ground finite sets are finite tables of ground values, hence belong to the ground model.

We obtain countably many maps from $V$ into the fixed ground graph:
$$
L_{k,m,n}(v)=(k,m,v,\theta_n\!\upharpoonright F_v(k)).
$$
These maps need not be homomorphisms on every pair.

## Detecting every edge and pulling back a cover

In fact the maps detect every pair with $B_{uv}\ne0$, not only pairs realized as edges in this extension. Fix such a pair and work on its joint ground support. By finite-coordinate density there is a cylinder $[f]$ on $S_u\cup S_v$ with $\mu(B_{uv}\mid[f])>11/12$. No requirement that the actual random assignment extend $f$ is used. Let $m=|\operatorname{dom}f|$. Approximate $B_{uv}\cap[f]$ in measure within $\delta_m$ by a clopen subset of $[f]$. Freezing the bits of $f$ in a formula for that clopen set writes it as $[f]\cap D$ where $D$ depends on finitely many coordinates $E_0$ disjoint from $\operatorname{dom}f$ and contained in $S_u\cup S_v$.

Both elementary approximation claims use only the density in measure of the algebra of finite-coordinate clopen sets. For the first, approximate a positive event $B$ by such a clopen $C$ with error $<\mu(B)/30$. Then $\mu(B\mid C)>11/12$; partitioning $C$ into finitely many atoms gives one cylinder with at least that density. For the second, intersect the clopen approximant with $[f]$, which cannot increase the error for the target $B\cap[f]$. All these finite objects may be taken in the ground model.

Choose $k$ so $F_u(k)\cup F_v(k)$ includes $\operatorname{dom}f\cup E_0$. On this finite union assign the bits of $f$ and put $*$ on **every other** coordinate. Take $\theta_n$ realizing this finite ternary assignment. The two restricted labels agree exactly on their common domain, their combined binary part is precisely $f$, and their star coordinates include $E_0$. Hence $L_{k,m,n}(u)$ and $L_{k,m,n}(v)$ form an edge of $H$. Nothing requires corresponding coordinates to enter $F_u$ and $F_v$ at the same stage.

In any extension containing $p$, every actual edge has $B_{uv}\ne0$ and is therefore detected by some one of these maps. If the ground graph $H$ had a ground countable triangle-free edge cover $(H_j)$, the same fixed cover would remain valid in this extension, since failure of covering or triangle-freeness is witnessed by finitely many ground vertices. On $G$, take the edge sets
$$
 E(G)\cap L_{k,m,n}^{-1}(E(H_j)).
$$
They cover $G$ by detection. Any triangle in one set would map to three distinct pairwise adjacent vertices in $H_j$, which is impossible. The four natural indices give only countably many sets, contradicting what $p$ forces. Thus $H$ is a ground witness under the stated hypothesis.

## Composition with coloured shared residuals

The theorem also completes the descent from the $J$-coordinate layer in [RandomResidualTernaryDescent.md](RandomResidualTernaryDescent.md) without assuming synchronized *vertex* ranks. That result gives a $J$-name $H_t$ with edge values supported on $T_e=S_u\cup S_v$ and a positive $J$-condition $q$ forcing the Ramsey property. If the present formulation uses $q\wedge\|e\in H_t\|$, add any countable support of $q$ to every $S_v$. Probability-algebra elements have countable-coordinate representatives, and adjoining this common countable set preserves the only support hypothesis needed here. Apply the vertex-local theorem entirely inside the original ground model, with forcing $\mathbb B_J$.

Thus, for the mixed vertex/residual setup, an injection into ground reals on each shared residual support $W_e$ suffices for full ground descent. A ground injection on all of $I$ or on the vertex supports is unnecessary. If the residual supports are absent, the conclusion requires just the countable vertex-local support assumption of the theorem. These are conditional constructions, without any assertion that arbitrary graph names have those support properties.
