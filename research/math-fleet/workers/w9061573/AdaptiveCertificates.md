# Cutoff-dependent certificates for Erdős problem 25

The new estimate concerns partitions that can change with the observation cutoff. If the remaining first-hit classes have total Haar measure $\beta_J$, the normalized harmonic mass of their points certified by a disjoint cylinder of period $d\le K n H_X$ is at most $(1+K)\beta_J$. One may sample the certifying periods and average this bound. The worker's existing FirstHitBounds.md already proves the fixed-partition decomposition into early representatives and late rays of ordinary density $\beta$. Its statement and the uniform bound needed below are recalled here. The companion note DisjointCertificates.md gives a stronger consequence of a short certificate anywhere in a first-hit class, using a published bound for disjoint congruence classes with distinct moduli.

Let $q_1<q_2<\cdots$ be positive integers, one residue $a_i\pmod {q_i}$ per integer. Write
$C_i=[a_i]_{q_i}$ for a full congruence cylinder, $B_i=C_i\cap\{n:n\ge q_i\}\cap\mathbb N$ for its activated positive points, and $B=\bigcup_i B_i$. Equip the profinite integers with uniform probability measure $\mu$. All uses of $\mu$ below reduce to counting residue classes modulo a finite common multiple, followed by countable addition for disjoint sets. Set $H_X=\sum_{1\le n\le X}1/n$ and $H_S(X)=\sum_{n\in S,\,1\le n\le X}1/n$.

## The fixed-partition identity from FirstHitBounds.md

Put $F_i=C_i\setminus\bigcup_{j<i}C_j$. When $n\ge q_i$, every earlier row has already activated. The first row to remove $n$ is therefore $i$ precisely when $n\in F_i$ and $n\ge q_i$. The $F_i$ are disjoint. Each is a finite union of full cylinders $[b]_d$ with $0\le b<d$. One always has the choice $d=\operatorname{lcm}(q_1,\ldots,q_i)$, testing the entire finite list on each residue separately. More generally use any fixed disjoint finite partition of each $F_i$ into full congruence cylinders. For every nonempty such cylinder, $q_i\mid d$: the points $b$ and $b+d$ both lie in $C_i$. In particular $q_i\le d$.

For a constituent cylinder $c=[b]_d\subseteq F_i$, let $G_c=\{b+kd:k\ge1\}$. Its contribution to $B$ is exactly $G_c$ and, if $q_i\le b$, the single point $b$. All these contributions across the partition are disjoint, including the exceptional singletons. This also covers $b=0$, when no singleton is present.

Set $G=\bigcup_cG_c$, $E=\{b:q_i\le b,\ [b]_d\text{ is a constituent of }F_i\}$ and $\beta=\sum_i\mu(F_i)=\sum_c1/d_c\le1$. For every $X\ge1$, points of $G_c\cap[1,X]$ have distinct positive quotients $k=(n-b)/d\le X/d$, so their number is at most $\lfloor X/d\rfloor$. For a fixed ray the number divided by $X$ tends to $1/d$. For any finite set $T$ of rays, the lower natural density of $G$ is at least $\sum_{c\in T}1/d_c$, while its upper density is at most that same quantity plus $\sum_{c\notin T}1/d_c$, by the uniform bound at every $X$. Taking an increasing exhaustion by finite $T$ proves $d(G)=\beta$. Partial summation gives $H_G(X)/H_X\to\beta$. Consequently

$$
  H_B(X)/H_X=\beta+H_E(X)/H_X+o(1).
$$

Existence of logarithmic density for the original survivor set is equivalent to existence of logarithmic density for $E$. Agreement with the limit $1-\beta$ of the surviving finite-prefix densities is equivalent to logarithmic nullity of $E$. A positive limiting logarithmic density for $E$ would still give existence. The identity does not rule that possibility out.

## Recurrence times visible to harmonic density

For each $b\in E$ write $d_b$ for the period of its unique constituent. For every fixed $K>0$,

$$
 \frac{1}{H_X}\sum_{\substack{b\in E,\ b\le X\\d_b\le K b H_X}}\frac1b\longrightarrow0 .
$$

Indeed, a fixed finite initial group of roots contributes $O(1)/H_X$. On its complement the defining inequality gives $1/(b H_X)\le K/d_b$; the sum of $1/d_b$ over that complement tends to zero as the finite group increases, independently of $X$. The factor $H_X$ enters exactly once. A diagonal choice supplies a system- and partition-dependent $K(X)\to\infty$ for which the conclusion still holds. Likewise $X^{-1}\#\{b\in E:b\le X,\ d_b\le KX\}\to0$. In particular, $d_b=O(b\log(2b))$ on all exceptional roots suffices for the expected logarithmic density, without a restriction on residues.

## Partitions may be chosen adaptively at each cutoff

Write $T_J=\bigcup_{i>J}(B_i\setminus\bigcup_{j<i}B_j)$ for the activated tail of new first hits and $\beta_J=\sum_{i>J}\mu(F_i)\downarrow0$. Fix $X,J,K>0$. For each $i>J$, choose a disjoint collection of full cylinders contained in $F_i$; the collections need not exhaust $F_i$, and may depend on $X,J,K$. Say that $n\in T_J\cap[1,X]$ is certified if it belongs to a chosen cylinder of period $d\le K n H_X$. Then

$$
  H_{\rm certified}(X)/H_X\le(1+K)\beta_J .
$$

For each chosen $[b]_d$, late points contribute at most $\sum_{1\le k\le X}1/(kd)\le H_X/d$. For its single possible early point $n=b$, successful certification gives $1/b\le K H_X/d$. The cylinders being disjoint, their $1/d$ sum is at most $\beta_J$. This proof is uniform over all choices and proves the same inequality in expectation for any random choice. It also proves a sufficient criterion. For some fixed $K>0$, if there exist such choices at each cutoff for which the expected normalized mass of uncertified tail first hits tends to zero in the order $\lim_{J\to\infty}\limsup_{X\to\infty}$, then the original survivors have logarithmic density $1-\beta$. The distinction between fixed $K$ and the later limit in $J$ matters.

Purity can be weakened. Fix $0<\rho\le1$. For each label $i$, allow a disjoint collection of cylinders $C\subseteq C_i$ such that $\mu(C\cap F_i)\ge\rho\mu(C)$. Collections for different labels may now overlap. Sum their measures with multiplicity. Within each label the intersections $C\cap F_i$ are disjoint, and the $F_i$ are disjoint across labels, hence this sum is at most $\beta_J/\rho$. Applying the same two bounds to each cylinder individually gives normalized harmonic mass at most $(1+K)\beta_J/\rho$ for the corresponding actual first-hit points with $d\le K nH_X$. In particular if a random rule gives every such tail first hit a probability at least $\eta>0$ of successful certification under that size cutoff, the normalized total tail is at most $(1+K)\beta_J/(\rho\eta)$. The constants $K,\rho,\eta$ are fixed as $J$ increases.

For a single original row at scale $X$ the crude bound already has a sharper dependence on $q_i$. Its harmonic mass up to $X$ is at most $H_{\lfloor X/q_i\rfloor}/q_i$ since its points have the form $a_i+kq_i$, $k\ge1$. For any fixed $K>0$ the tail rows satisfying

$$
 H_{\lfloor X/q_i\rfloor}\le K H_X q_i\mu(F_i)
$$

therefore contribute at most $K\beta_J$ in normalized harmonic mass. In particular, among rows $cX\le q_i\le X$ with fixed $c>0$, an anomalous contribution must persist after discarding all rows of relative Haar survival $q_i\mu(F_i)\ge H_{\lfloor 1/c\rfloor}/(K H_X)$.

There is an exact arithmetic test for whether the cylinder through a first-hit point $n$ certifies its label. It is

$$
 [n]_d\subseteq F_i\quad\Longleftrightarrow\quad
 q_i\mid d\quad\hbox{and}\quad
 \gcd(d,q_j)\nmid (n-a_j)\ \text{for each }j<i.
$$

Containment in $C_i$ was checked above. Generalized CRT says that $[n]_d$ intersects $C_j$ precisely when their residues agree modulo $\gcd(d,q_j)$.

One explicit randomized test uses a single random period per first label $i$, so all its successful residue classes are automatically disjoint. Let $e_p=\max_{j\le i}v_p(q_j)$, $f_p=v_p(q_i)$, and $h_p=e_p-f_p$. Independently for each $p$ with $h_p>0$, add $p^{h_p}$ to the factorization of $q_i$ with probability $t_p$, forming $D_i$. For $n\in F_i$, only earlier $j$ satisfying $\gcd(q_i,q_j)\mid n-a_j$ need a further witness. For each such $j$, let $W_j(n)$ consist of the primes $p\mid q_j$ for which $n\not\equiv a_j\pmod{p^{v_p(q_j)}}$. The set is nonempty, all its primes have $h_p>0$, and selecting any one of them removes that $j$. The probability of failing certification at $n$ is at most

$$
 \sum_{j\,\text{needing a witness}}\prod_{p\in W_j(n)}(1-t_p)
 +\inf_{s>0}\left(\frac{q_i}{KnH_X}\right)^s
 \prod_{p:h_p>0}\bigl(1+t_p(p^{s h_p}-1)\bigr).
$$

This is the union bound and Markov's inequality for $D_i^s$. Truncate the upper bound at one if desired. The probabilities may depend on $i,J,X$, and on the given system, but a sampled $D_i$ is used for all points of label $i$. There is no argument here bounding this failure probability for unrestricted input.

## Why disjointness and summable cylinder measures alone cannot finish the problem

Fix $\varepsilon>0$. Enumerate a disjoint family of full cylinders recursively: at step $i$, let $b_i$ be the least positive integer not in an earlier cylinder and choose $d_i>b_i$ divisible by all earlier periods and by $i$, with $1/d_i<\varepsilon 2^{-i}$. Then $[b_i]_{d_i}$ is disjoint from the earlier cylinders, and every positive integer eventually belongs to one. For $\varepsilon<1$ the recursion cannot terminate, since no finite family of density less than one covers every integer. Their total measure is less than $\varepsilon$ and $b_i\ge i$. The union of late rays has density $\sum_i1/d_i<\varepsilon$, so its early roots have density greater than $1-\varepsilon$. These chosen cylinders need not equal the full first-hit sets of a legitimate one-residue-per-modulus system. This construction pinpoints where a proof must use the exact exclusions imposed by prior rows.

## Related sources

Przemysław Chojecki, *Truncated Congruence Sieves and Erdős Problem 25*, March 2026, sections 4–6, gives the original first-kill and quotient-sieve decomposition and a finite obstruction. [Paper](https://www.ulam.ai/research/erdos25.pdf)

The public investigations on basic reductions and conditioned endpoint blocks treat prior work and obstructions to uniformly charging a dyadic block to its incremental measure. [Basic reductions](https://erdosproblems.ai/wiki/research/erdos_25/basic_reductions) · [Conditioned endpoint blocks](https://erdosproblems.ai/wiki/research/erdos_25/conditioned_endpoint_blocks)
