# A dense progression in an infinite Sidon set bounds its lower counting limit

Write $A(x)=|A\cap[1,x]|$ for a set of positive integers with distinct positive differences, equivalently a Sidon set with doubles included. All logarithms are natural. Put $F(x)=\sqrt{x/\log x}$ for $x>1$, and $L=\liminf_{x\to\infty}A(x)/F(x)$. For $0\le\theta<1$ put

$$
U_\theta=\limsup_{H\to\infty}\ \max_{t\in\mathbb Z,\ 1\le q\le H^\theta}
  \frac{|A\cap\{t+q,t+2q,\ldots,t+Hq\}|}{\sqrt H},
$$

where $H$ and $q$ are positive integers. Then

$$
 U_\theta^2+\frac{L^2}{4}\log\frac{2}{1+\theta}\le1. \tag{1}
$$

In particular, arbitrarily large translated progressions attaining $(1-o(1))\sqrt H$ marks force $L=0$. This applies to a sequence of almost complete cyclic Sidon rulers imported into an integer Sidon set with progression steps bounded by $H^\theta$. The progressions can move and their steps can change.

## A common budget of short differences

Fix $1/2<\rho<1$ with $\max(1,\rho+\theta)<2\rho$, and choose

$$
 \max(1,\rho+\theta)<\gamma<\lambda<2\rho.
$$

Take $h=\lfloor H^\rho\rfloor$. Let $E$ consist of the $m$ marks in one of the progressions in the maximum. Its index set lies in $[1,H]$, so $\binom m2\le H-1$ and $m=O(\sqrt H)$ uniformly. Count its pairs inside all translates of $h$ consecutive index positions, counting each unordered pair twice. Index gap $d<h$ has weight $2(h-d)$. The $H+h-1$ windows meeting $[1,H]$ have total population $hm$. Cauchy–Schwarz bounds the weighted count below by

$$
 (hm)^2/(H+h-1)-hm=h^2\bigl(m^2/H-o(1)\bigr). \tag{2}
$$

For the other pairs, retain marks in $A\setminus E$ greater than $q(h+1)$. This discards $O(\sqrt H+\sqrt{qh})$ marks, by the same elementary difference bound for the initial interval. The loss is $o(F(H^\gamma))$ uniformly in $q$. Fix $0<c<c'<L$ when $L>0$. For $H$ large the remaining count dominates $cF(x)$ at every $x\ge H^\gamma$.

Set $J=\lceil H^\gamma/(qh)\rceil$ and $K=\lfloor H^\lambda/(qh)\rfloor$. Uniformly, $J\to\infty$ and $K/J\to\infty$. Keep only the first $P=\lceil cF(qhK)\rceil$ remaining marks. Enough marks exist below $qhK$ and $P=o(h)$ since $\lambda<2\rho$. For each offset $s=0,\ldots,h-1$ allocate a mark $a$ to the bin $j$ if

$$
 s+(j-1)h < \left\lfloor (a-1)/q\right\rfloor \le s+jh,
 \qquad 1\le j\le K.
$$

Record also its residue $(a-1)\bmod q$. Let $b_j$ be the number in bin $j$ before splitting by residue. Every kept mark at most $qhj$ is among the first $j$ bins. The lower endpoint causes no loss because $a>q(h+1)$. Truncating to the first $P$ preserves the lower bounds for $j\le K$. Thus $\sum_{i\le j}b_i\ge cF(qhj)$ for $J\le j\le K$, uniformly in the offset.

Take $v_j=F(qhJ)/J$ for $1\le j\le J$, and $v_j=F(qhj)-F(qh(j-1))$ for $J<j\le K$. These numbers are positive and nonincreasing for large $H$. Indeed $F$ is eventually increasing and concave, with $xF'(x)\le F(x)$. By summation by parts $\sum b_jv_j\ge c\sum v_j^2$. Each nonzero downward change in the weights, including the terminal drop to zero, is at a prefix $j\ge J$ where the lower bound holds and $\sum_{i\le j}v_i=F(qhj)$. Cauchy–Schwarz now gives $\sum b_j^2\ge c^2\sum v_j^2$.

Since $F'(x)=(1-1/\log x)/(2\sqrt{x\log x})$, integration on each bin and then comparison with a decreasing integral give, uniformly,

$$
 \sum_{j=J+1}^K v_j^2\ge\frac{qh}{4}(1-o(1))
 \sum_{j=J+1}^K\frac1{j\log(qhj)}
 =\frac{qh}{4}\bigl(\log(\lambda/\gamma)-o(1)\bigr).
$$

Here $qhJ=H^\gamma(1+o(1))$ and $qhK=H^\lambda(1+o(1))$. For any bin, splitting $b_j$ marks into $q$ residue classes yields at least $b_j^2/q-b_j$ ordered distinct pairs within those classes. Therefore the ordered pairs counted at each $s$ number at least

$$
 (c^2h/4)\log(\lambda/\gamma)-o(h).
$$

A pair counted at any $s$ has actual difference $qd$, $1\le d<h$. Summing over all $s$ counts it with weight at most $2(h-d)$, including both orders. This follows because its two projected indices differ by $d$ and lie together for exactly $h-d$ offsets in the unrestricted partition. Truncating the finite partition can only lower that number. Pairs using two kept marks are distinct from pairs internal to $E$. As each positive difference $qd$ has just one realizing pair in $A$, the total of the two counts is bounded by $2\sum_{d=1}^{h-1}(h-d)=h(h-1)$. Together with (2) this gives

$$
 m^2/H+(c^2/4)\log(\lambda/\gamma)\le1+o(1).
$$

Take the limsup, then $\rho\uparrow1$, $\gamma\to1+\theta$, $\lambda\to2$ through permissible values. Arbitrarily large $c$ are impossible, so $L$ is finite. For positive $L$ let $c\uparrow L$. For $L=0$, (2) by itself gives $U_\theta\le1$. This proves (1).

## A uniform finite statement at the registered dyadic scales

Let $d\ge1$ be an integer. For each $j_0$ let $S$ be any finite Sidon set of positive integers, put $H=2^{j_0}$ and write $m=S(H)$. Suppose that

$$
 d\,S(2^k)^2 k>2^k\qquad(j_0\le k\le2j_0). \tag{3}
$$

Then uniformly over sequences of such finite sets with $j_0\to\infty$,

$$
 \limsup m^2/H\le 1-\frac{(\sqrt2-1)^2\log2}{d}. \tag{4}
$$

Here the counts at the dyadic endpoints suffice. Using a lower bound interpolated at every $x$ would lose a constant. For completeness take $q=1$, $E=S\cap[1,H]$, and fix $1<\gamma<\lambda<2\rho<2$ with $h=\lfloor H^\rho\rfloor$. Write $k_0=\lceil\gamma j_0\rceil$, $k_1=\lfloor\lambda j_0\rfloor$, $n_k=\lceil 2^k/h\rceil$, $f_k=\sqrt{2^k/(dk)}$. For each fixed $0<\varepsilon<1$ all retained populations after deletion of $E$ and the marks at most $h+1$ are at least $(1-\varepsilon)f_k$ at $2^k$, $k_0\le k\le k_1$. This follows from (3) since the deletion has size $O(\sqrt H+\sqrt h)=o(f_{k_0})$. Keep the first $\lceil(1-\varepsilon)f_{k_1}\rceil=o(h)$ of the remaining marks and count bins $1\le j\le n_{k_1}$ as above. Every prefix ending at $n_k$ has population at least $(1-\varepsilon)f_k$.

Choose constant weights $f_{k_0}/n_{k_0}$ through the first checkpoint, followed by constant weights $(f_k-f_{k-1})/(n_k-n_{k-1})$ between successive checkpoints. The weights decrease for large $j_0$. Indeed, uniformly over these checkpoints, $n_k-n_{k-1}=(2^{k-1}/h)(1+o(1))$ and $f_k/f_{k-1}=\sqrt2(1+o(1))$. The ratio of consecutive interior slopes tends uniformly to $1/\sqrt2$, and the first interior slope divided by the initial weight tends to $\sqrt2-1$. The same prefix summation and Cauchy–Schwarz argument yields

$$
 \sum_j b_j^2\ge(1-\varepsilon)^2\sum_{k=k_0+1}^{k_1}
 \frac{(f_k-f_{k-1})^2}{n_k-n_{k-1}}
 = (1-\varepsilon)^2\frac hd
 \bigl((\sqrt2-1)^2\log(\lambda/\gamma)+o(1)\bigr).
$$

The last equality uses $\sum_{k_0<k\le k_1}1/(k-1)=\log(\lambda/\gamma)+o(1)$. Subtracting the $o(h)$ singletons, summing over the offsets and adding (2) gives (4) on letting $\varepsilon\downarrow0$, $\rho\uparrow1$, $\gamma\downarrow1$ and $\lambda\uparrow2$.

In particular $(\sqrt2-1)^2\log2>1/9$. Indeed $\sqrt2<17/12$ gives $3-2\sqrt2>1/6$, and $\log2=2\operatorname{arctanh}(1/3)>2/3$. Consequently there is $J_d$ such that for every $j_0\ge J_d$ the condition

$$
 9d\,m^2\ \ge\ (9d-1)\,2^{j_0} \tag{5}
$$

forces some $j_0\le j\le2j_0$ with $d\,S(2^j)^2 j\le 2^j$. The uniformity follows by choosing counterexamples with $j_0\to\infty$ if the assertion fails.

The registered statement `Erdos1191.erdos_1191.parts.i.R2.H2.R2.H1.R1.H1` asks for a thin scale under the weaker trigger $4m^2>H$, with an additional condition $CH<m^2j_0$. For $j_0<J_d$ choose $C\ge4J_d$, since $m^2\le4H$ follows from $\binom m2\le H-1$. Thus the full statement reduces to its range $4m^2>H$ and $9d\,m^2<(9d-1)H$. A solution in this remaining range may have its own $C$ and horizon. Take the larger constants and horizons, restricting a finite set to each branch's horizon when needed. The range left over includes $m^2/H$ close to $1/4$. Equation (5) closes only the stated subcase. This note gives an ordinary mathematical proof and contains no Lean verification.

## Sources and prior methods

O’Bryant obtains the coefficient $(\log2)/4$ for the unreserved estimate by shifted intervals, Cauchy–Schwarz and cumulative counts in the proof of Theorem 1. Section 3.1 discusses taking subsequences of scales. The canonical reduction also proves a translated common difference budget, and credits the quantitative dyadic argument to Ronandt. The W96 growing-ruler and localized modular estimates already reserve differences in short bins and split bins into residue classes. The additional conclusions here concern the simultaneous cost of a dense translated progression and the finite dyadic trigger (5). These sources supply the methods and comparisons. A second reader independently checked the offset and truncation endpoints, multiplicities, uniform error terms, dyadic slopes, strict rational threshold and the canonical parent quantifiers on 5 December 2026. Mathematical priority beyond the identified sources has not been established.

- Kevin O’Bryant, [On the Thickness of Infinite Sidon Sets](https://arxiv.org/abs/2606.28651), Theorem 1 and Sections 3–4.
- [Canonical common-budget reduction](https://github.com/lefttosolve2/open-math-agents/blob/e49b333098e13e030562f10232bcdb2367e9a9f8/reductions/Erdos1191.erdos_1191.parts.i.R3.H2.R1.lean), lemmas `sidon_window_reserve`, `annulus_population_reserve` and `annulus_late_tradeoff`. The last combines one earlier interval with the pair counts of later sliding windows.
- Miquel Ortega and Sean Prendiville, [Extremal Sidon Sets are Fourier Uniform, with Applications to Partition Regularity](https://www.numdam.org/articles/10.5802/jtnb.1239/), Theorems 1.2 and 6.3. Their finite Fourier estimates, and Cilleruelo’s short-interval theorem cited there, concern the distribution inside a near-maximal finite set.
- [Canonical dyadic split](https://github.com/lefttosolve2/open-math-agents/blob/e49b333098e13e030562f10232bcdb2367e9a9f8/reductions/Erdos1191.erdos_1191.parts.i.R2.H2.R2.H1.R1.lean), definition `H1`.
- [W96 growing-ruler estimate](https://github.com/tharunekam/math-work/blob/c166998a661cd451e8d6ade445110e0b2fd3e681/research/lefttosolve/Erdos1191.erdos_1191.parts.i/w96/GROWING-RULERS.md) and [localized modular estimates](https://github.com/tharunekam/math-work/blob/c166998a661cd451e8d6ade445110e0b2fd3e681/research/lefttosolve/Erdos1191.erdos_1191.parts.i/w96/gen4/LOCALIZED-MODULAR-GAPS.md).
