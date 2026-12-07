# Full gap counts cannot approach a critical profile in logarithmic measure

Let $A$ satisfy the original three-term multiset uniqueness condition. Write $m(H)=|A\cap[1,H]|$, $G(H)=|(A-A)\cap[1,H]|$ and $F(H)=G(H)^3/H^2$ for positive integer $H$. Every difference in $G$ uses the entire set. The two elementary scalar comparisons used below have pinned Lean proofs in `DirectedForwardScalar.lean` and `CriticalGapComparisonStrips.lean`. The current proof of the full logarithmic-measure statement is the argument below.

Suppose the original counting liminf is nonzero. The two-sided original gap estimate supplies constants $0<c\le C<\infty$ such that $c\le F(H)\le C$ at all large $H$. The finite forward band theorem in `ForwardMovingDip.lean`, followed by `RelativeForwardScalar.relative` with $K=8$, supplies integers $L\ge1,n$ with the following property. At each $s\ge n$, put $R=s^3$. There is a site $a\in A$, $R<a\le LR$, such that $8a[G(a+R)-G(a)]<RG(a)$. Its checked scalar consequence is
$$
 F(a+R)<(1-R/(4a))F(a)\le (1-1/(4L))F(a).
$$

Set $t=128L$, $y=a+R$. For any integers
$$
 a\le x\le (1+1/t)a,\qquad y/(1+1/t)\le z\le y
$$
one has
$$
 F(z)<(1-16/t)F(x).
$$
Thus all pairs formed by these two intervals have a profile separation of at least $16c/t$. The anchors at the starts of the drops belong to $A$. The short comparison intervals consist of ordinary physical integer arguments, with no membership restriction.

To verify the separation, use monotonicity of $G$ to compare its value at $x$ from below by $G(a)$ and its value at $z$ from above by $G(y)$. Then
$$
 F(z)/F(x)\le(1+1/t)^4 F(y)/F(a)
 <(1+1/t)^4(1-32/t)<1-16/t.
$$
The last strict inequality follows from $(t-32)(t+1)^4<(t-16)t^4$ for every integer $t\ge128$. The exact polynomial remainder after $t=128+u$ has coefficients $3480174496,106708095,1226684,6266,12$, in increasing degree. The Lean comparisons use natural numbers and cross multiplication, so division introduces no boundary assumptions. The intervals are disjoint because $y/a\ge1+1/L>(1+1/t)^2$.

For convenience put $B=2(L+1)$ and $\delta=4c/t$. Both intervals lie in $[R,BR]$. For every real number $b$, at least one of these entire intervals obeys $|F(h)-b|>\delta$ for all its integer arguments. Indeed, if each interval contained an argument of distance at most $\delta$ from $b$, their difference would be at most $2\delta<16c/t$. When $R\ge4(t+1)$, each interval contains at least $R/(2(t+1))$ integers, all at most $BR$. In particular
$$
 \sum_{R\le h\le BR\, :\, |F(h)-b|>\delta} \frac1h
 \ \ge\ \frac{1}{2B(t+1)}.
$$
The baseline $b$ may be chosen separately for each $R$. There is no dependence on a limiting distribution or an averaging choice.

The same conclusion holds with $[X,8BX]$ for **every sufficiently large integer** $X$, by taking $s=\lceil X^{1/3}\rceil$. It follows that any sequence of arbitrarily late physical windows of every prescribed fixed aspect on which $F$ approaches a possibly changing constant in logarithmic measure forces the original zero conclusion. More explicitly, it suffices that for each integer $D\ge2$ and every $j,n\ge1$ there are $X\ge n$ and $b\in\mathbb R$ for which the logarithmic mass of $|F(h)-b|>1/j$ on $[X,DX]$ is less than $1/j$. Choose $D=8B$ and take $j$ large in the preceding inequality.

A positive lower bound on longer intervals follows by packing the disjoint intervals $[X,B'X]$ for $X=X_0,(B'+1)X_0,(B'+1)^2X_0,\ldots$, with $B'=8B$. Each complete block incurs at least $1/(2B(t+1))$ of logarithmic mass away from any chosen constant. The fraction of log mass in the exceptional set is therefore bounded below along every multiplicatively long moving interval, uniformly in its constant. In particular any counterexample must exhibit more than isolated pointwise excursions of the critical gap profile.
