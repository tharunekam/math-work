# Prime-power layers in the repeated-41 binary forest

Under the repeated-41 H2 hypotheses, let $a=2u$ be the binary exponent, $k=\omega(u)$ the number of distinct prime divisors of $u$, and $w=\Omega(u)=\sum_{p\mid u}v_p(u)$ their number counted with multiplicity. Let $D$ be the number of copies of 41 supplied by the entire binary descendant forest, counted with valuation. Write $x_+=\max(x,0)$. Then

$$
D\ \ge\ 806816\,(w+k-4)_+ + 240833\,(w-4)_+ .
$$

The bound charges one additional disjoint sector for every occurrence of a prime divisor of $u$ beyond its first. It is a conditional lower bound. The registered H2 problem asks for a uniform upper bound on $a$.

## Hypotheses and forest identity

Write $e=v_{41}(n)$ and $X$ for the ordinary primes. We use the repeated-41 unitary balance
$$
 (2^a+1)(41^e+1)\prod_{q\in X}(q+1)
   = 2^{a+1}41^e\prod_{q\in X}q .
$$
Every ordinary prime $q$ occurs once on the right and has a unique supplier on the left. The binary factor $N_u=4^u+1$ is odd and free of 41 under the repeated-41 hypotheses, hence a squarefree product of ordinary primes. The integer $u$ is odd, and every prime $p\mid u$ satisfies $p\ge1523$ and $p\equiv1,3\pmod8$. The ten primes
$$
 K=\{3,5,7,13,127,163,1303,3301,3361,8191\}
$$
belong to $X$. These are the inputs from the [H2 handoff](../handoff.md), [divisor restrictions](../divisor-classes.md), and [binary forest split](../forest-valuation-split/README.md).

Every binary root is an ordinary prime dividing $N_u$. A root's tree contains all its ordinary descendants along the supplier edges $q\to\ell$ when $\ell\mid q+1$. The edges decrease and suppliers are unique, so distinct binary roots have disjoint complete trees. The root 5 has tree exactly $\{5,3\}$, since $5+1=2\cdot3$ and $3+1=4$. For any $G>1$ dividing $N_u$, take the union $U$ of the complete trees rooted at the primes dividing $G$. Set
$$
 E_U=\prod_{q\in U}(1+1/q),\qquad
 B_U=\sum_{q\in U}v_2(q+1),\qquad V_U=\sum_{q\in U}v_{41}(q+1).
$$
In the product of the $q+1$, the ordinary prime factors are exactly the nonroots of $U$, each appearing once. Cancellation, using squarefreeness of $G$, gives $2^{B_U}41^{V_U}=G E_U$. Also $E_U>1$. We call $U$ unanchored if $U\cap K=\varnothing$. In that case $E_U E(K)<2$, where $E(K)=\prod_{q\in K}(1+1/q)$. Indeed the full balance gives $(1+2^{-a})(1+41^{-e})\prod_{q\in X}(1+1/q)=2$, with both exceptional factors strictly above 1.

## Selecting a quotient at each higher prime power

For positive odd $t$, put
$$
 N_t=4^t+1,\qquad F_{\pm}(t)=2^t\pm2^{(t+1)/2}+1 .
$$
The two positive odd factors $F_+(t),F_-(t)$ multiply to $N_t$ and are coprime, since their difference is a power of two. If $t\mid u$, then $N_t\mid N_u$ since $u/t$ is odd. In particular $N_t$ is squarefree and contains just one copy of 5.

At the first level of a prime $p\mid u$, take both products $F_\pm(p)/h$, where $h=5$ for the factor divisible by 5 and $h=1$ for the other. Both products exceed 1, are coprime, and omit 5. For these two sectors the [prime-level forest argument](../aurifeuillean-forests/README.md) excludes $V_U=0$ for $h=1$, including the case where $F_-(p)$ is the unstripped factor.

For each higher level $2\le j\le v_p(u)$, put $m=p^{j-1}$ and $d=mp$. Select the sign $\sigma=-$ if $p\equiv1\pmod8$ and $\sigma=+$ if $p\equiv3\pmod8$. Then $F_-(m)\mid F_\sigma(d)$ and $F_+(m)\mid F_{-\sigma}(d)$. These are the two sign specializations of the [signed divisibility lemmas](../../../../lemmas/PrimePowerSectorFactors.lean). Define
$$
 G=\frac{F_\sigma(d)}{F_-(m)},\qquad
 G'=\frac{F_{-\sigma}(d)}{F_+(m)} .
$$
Both are positive integers and $GG'=N_d/N_m$. We select only the sector for $G$. Since $N_d$ is squarefree, $N_d/N_m$ is coprime to $N_m$. Thus $5\nmid G$, and no selected product from a lower level of this same prime can share a root with $G$, since all of those products divide $N_m$.

For distinct primes $p,q\mid u$ and positive indices $i,j$, one has $\gcd(N_{p^i},N_{q^j})=5$. Indeed their gcd $g$ is odd and divisible by 5. The order of 4 modulo $g$ divides both $2p^i$ and $2q^j$, and thus divides 2. Since $p^i$ is odd, $4\equiv4^{p^i}\equiv-1\pmod g$, giving $g\mid5$. Each selected product omits 5. Together with coprimality within a first-level pair and the squarefree argument at higher levels, this proves that all selected products have pairwise disjoint root sets. Their complete descendant forests are therefore pairwise disjoint.

## Exact Euler interval for the new sector

Normalize $F_s(t)$ by $C_s(t)=F_s(t)/2^t=1+s x_t+x_t^2/2$, where $s\in\{-1,1\}$ and $x_t=2^{-(t-1)/2}$. For a higher level write $x=x_m$, $y=x_d$ and $n_0=2^{761}$. Here $0<x\le1/n_0$ since $m\ge1523$, and $0<y\le x/2$ since $d\ge m+2$. Thus
$$
 C_-(m)=1-x+x^2/2 < 1-x/2
    \le 1-y < 1-y+y^2/2 \le C_\sigma(d).
$$
This is the reason to divide by the smaller antecedent. The normalized quotient $C=G/2^{d-m}=C_\sigma(d)/C_-(m)$ strictly exceeds 1, so $G>1$ and the forest is nonempty. Also $C_\sigma(d)<1+2/n_0$ and $C_-(m)>1-1/n_0$. Consequently
$$
 1<C<\frac{n_0+2}{n_0-1}.
$$

For an unanchored higher sector, put $B=B_U$ and $V=V_U$. Forest cancellation and $E_U E(K)<2$ give
$$
 1<2^{B-(d-m)}41^V=C E_U
  <\frac{2(n_0+2)}{(n_0-1)E(K)} <\frac{100006}{100000}.
$$
The exact Euler factor is $E(K)=1184053764030464/592059539155265$. The last comparison is the integer inequality
$$
 200000\cdot592059539155265\,(n_0+2)
 <100006\cdot1184053764030464\,(n_0-1).
$$
The strict lower bound excludes $V=0$, since no integral power of two lies strictly between 1 and 2.

For clarity, the raw Euler window with arguments $h,B,V,r$ means
$$
 (2^{761}-1)2^r<2^{761}h2^B41^V,\qquad
 100000h2^B41^V<100006\cdot2^r .
$$
Every unanchored higher sector satisfies this window with $h=1,r=d-m,V\ge1$. At the first level the forest identity gives $h2^{B-p}41^V=C_\pm(p)E_U$. Since $1-2^{-761}<C_\pm(p)<1+2^{-760}$, the same upper comparison and $E_U>1$ give the window with $r=p$. For the unstripped factor use the prime-level positivity result above. The [certified Euler-window theorems](../../../../lemmas/RotationSectorBounds.lean), `Erdos1052.RotationSectorBounds.unshifted` and `shifted`, now give $V\ge1047649$ for each unanchored sector with $h=1$ and $V\ge806816$ for each with $h=5$.

## Summing the disjoint sectors

There are $k$ unstripped first-level sectors, $k$ sectors stripped of 5, and $w-k$ higher-level sectors. Thus $w+k$ sectors were selected, of which $w$ have $h=1$. Every sector omits the complete tree $\{5,3\}$. The remaining known primes form four components under supplier edges,
$$
 \{7,13,127,3301\},\quad \{163,1303\},\quad \{3361\},\quad \{8191\}.
$$
If a vertex of a component belongs to one selected forest, all vertices in the component lie in the same tree, because adjacent vertices share a supplier edge. At most four selected forests meet $K$. In particular at least $(w+k-4)_+$ sectors are unanchored and at least $(w-4)_+$ unstripped sectors are unanchored. This uses the same four-component count for both lower estimates. See the [known-component argument](../unanchored-sectors/README.md).

The full binary valuation $D$ dominates the sum of $V_U$ over these disjoint forests. Charging 806816 to every unanchored sector and a further $1047649-806816=240833$ to each unanchored unstripped sector gives the stated bound. When $u$ is squarefree one has $w=k$ and this specializes to the count for the prime-level sectors. The explicit signed divisibility and arithmetic window bounds have Lean declarations. The transfer through the unitary balance, the squarefree descendant forests, and the counting argument is the conditional mathematical proof in this note.
