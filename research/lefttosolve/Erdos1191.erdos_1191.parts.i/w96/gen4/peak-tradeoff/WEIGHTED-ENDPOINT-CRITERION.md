# One integer average for the critical density of a Sidon set

Let $A\subseteq\mathbb N_0$ be a Sidon set and let $A(x)=|A\cap[0,x]|$. Whenever a positive difference $d$ occurs, its representation is unique. Write $b_d$ for the smaller mark. Define the natural number
$$
 S_A(N)=\sum_{\substack{1\le d\le N\\d\text{ represented}}}
   \left\lfloor\sqrt{\frac{N}{1+b_d}}\right\rfloor .
$$
In integer arithmetic each summand is $\operatorname{isqrt}(N\mathbin{\mathrm{div}}(1+b_d))$. For a perfect difference set, the first $N$ entries of the endpoint sequence $a_d$ from Erdős 1194 determine the sum, by $b_d=a_d-d$. The test uses one integer horizon and involves neither logarithms nor an auxiliary cutoff.

Put $L=\liminf_{x\to\infty} A(x)\sqrt{\log(x)/x}$ and define $U$ by replacing the lower limit by the upper limit. Then
$$
   L^2\le\liminf_{N\to\infty}\frac{S_A(N)}N
   \le\limsup_{N\to\infty}\frac{S_A(N)}N\le U^2,
   \qquad
   L=0\quad\Longleftrightarrow\quad\liminf_{N\to\infty}\frac{S_A(N)}N=0.
$$
The upper inequality has content when $U<\infty$. In particular a finite limit $c$ of the critical normalized count gives the limit $c^2$ for the endpoint average. The implication from $L=0$ to a zero lower limit uses the square-window bound for Sidon counts and holds even if $U=\infty$.

Consequently Erdős 1191(i) is equivalent to the following elementary assertion about all perfect difference sequences:
$$
 \forall D,K\ge1\quad\exists N\ge K\qquad
    D\sum_{d=1}^N \operatorname{isqrt}\bigl(N\mathbin{\mathrm{div}}(1+a_d-d)\bigr)\le N .
$$
The universal assertion remains open. This equivalence supplies a single observable and quantitative implications in both directions. It includes no proof that the displayed mean is small for every perfect sequence.

## Finite comparison

Write $w_N(x)=\lfloor\sqrt{N/(1+x)}\rfloor$ and $W(X)=\sum_{x\in A,\,x\le X}(1+x)^{-1/2}$. For integers $0\le X\le N$,
$$
 [A(N)-A(X)]\sum_{x\in A,\,x\le X}w_N(x)
 \ \le S_A(N)\le A(2N)\sum_{x\in A,\,x\le N}w_N(x).                     \tag{1}
$$
For the lower bound take all ordered pairs with $x\le X<y\le N$. The differences $y-x$ are distinct, positive, and at most $N$. For the upper bound a nonzero summand has $x=b_d<N$ and $y=x+d\le2N$. More precisely, for $x\le X$ the number of upper partners is at most $A(N+X)$.

The elementary diagonal counterpart with a logarithm in the normalization follows immediately from $\binom{A(N)}2\le|\{d\le N:b_d\le N\}|\le\binom{A(2N)}2$. The square-root weight permits the test above to use natural numbers and a linear scale $N$.

## A pointwise comparison

The number of upper partners of a given lower mark $b$ is exactly $A(N+b)-A(b)$. Marks $b>N$ have zero weight, so
$$
 S_A(N)=\sum_{b\in A,\ b\le N}w_N(b)[A(N+b)-A(b)] .
$$
For $b\ge1$, the difference of the square bracket from $A(N)$ is bounded in absolute value by $2\sqrt b$. Indeed it is $[A(N+b)-A(N)]-A(b)$ and any interval of span $b$ has at most $2\sqrt b$ marks: its $m(m-1)/2$ distinct positive gaps fit in $[1,b]$. For $b=0$ the absolute error is at most one. Thus replacing the square bracket by $A(N)$ costs at most $2\sqrt N A(N)$ in the integer sum. Replacing $w_N(b)/\sqrt N$ by $(1+b)^{-1/2}$ costs between zero and $A(N)^2/\sqrt N\le2A(N)$ in the other direction. For every $N\ge1$ this gives the fully uniform estimate
$$
 -4A(N)\le S_A(N)/\sqrt N-A(N)W(N)\le2A(N).                  \tag{2}
$$
In particular, if $W(N)\to\infty$, then $S_A(N)\sim\sqrt N A(N)W(N)$ pointwise. The estimates below for $L$ and $U$ also follow directly from (2) and partial summation.

## A square-window estimate and partial summation

We use $\int_T^{T^2}A(t)^2t^{-2}\,dt=O(1)$ uniformly for $T\ge2$. This is the ordinary square-window estimate. For example apply the [finite smoothed count energy](CONTINUOUS-WINDOW-MOMENT.md) with window width comparable to $T$, empty distinguished set, and $A(T^2)=O(T)$. A possible mark zero changes only the absolute constant. Balog's presentation of Erdős's bound also gives this directly: his block-count inequalities (2.4)–(2.5) imply $W(T^2)-W(T)=O(\sqrt{\log T})$ by Cauchy–Schwarz. [Balog, *Additive Combinatorics*, Theorem 2.5](https://www.renyi.hu/~balog/ACcourse/LectureNotesNew.pdf). In the canonical formal corpus, the accepted proof of R3.H1 and Connor Anderson's R3.H2.R1 use the same $1/\sqrt{x}$ weight for marks in an interval with squared endpoints. [Accepted dyadic proof](https://github.com/lefttosolve2/open-math-agents/blob/cb151dc4c59778f93d1616d2876f36655f85e5d8/proofs/Erdos1191.erdos_1191.parts.i.R3.H1.lean) · [Published finite block lemmas](https://github.com/lefttosolve2/open-math-agents/blob/cb151dc4c59778f93d1616d2876f36655f85e5d8/reductions/Erdos1191.erdos_1191.parts.i.R3.H2.R1.lean).

Partial summation gives the exact relation
$$
 W(X)=\frac{A(X)}{\sqrt{1+X}}+\frac12\int_0^X\frac{A(t)}{(1+t)^{3/2}}\,dt .
$$
Cauchy–Schwarz on $[T,T^2]$ bounds the integral there by $O(\sqrt{\log T})$. Splitting at $T=2^{2^j}$ and summing a geometric progression yields $W(X)=O(\sqrt{\log(2+X)})$. This bound is uniform over Sidon sets. When $0<c<L$, the same identity and the eventual lower bound $A(t)\ge c\sqrt{t/\log t}$ give $W(X)\ge(c-o(1))\sqrt{\log X}$. Indeed the integrand is at least $(c-o(1))/(t\sqrt{\log t})$ as $t\to\infty$. With an eventual upper bound corresponding to $C>U$, it gives $W(X)\le(C+o(1))\sqrt{\log X}$.

## The limits

If $L=0$, choose $x_i\to\infty$ with critical normalized counts tending to zero and put $N_i=\lfloor x_i/2\rfloor$. By (1),
$$
 S_A(N_i)/N_i\le A(2N_i)W(N_i)/\sqrt{N_i}\longrightarrow0 .
$$

If $0<c<L$, take $X=\lfloor N/(\log N)^3\rfloor$ for all sufficiently large $N$. Then $A(X)=O(\sqrt X)=o(\sqrt{N/\log N})$, $\log X\sim\log N$, and uniformly for $x\le X$ the integer weight satisfies $w_N(x)\ge(1-o(1))\sqrt{N/(1+x)}$. The lower bound in (1) gives $S_A(N)/N\ge c^2-o(1)$. Taking $c\uparrow L$ proves the lower inequality and the reverse implication.

For $C>U$ finite split the upper sum at this same $X$. The part below $X$ is at most $A(N+X)W(X)/\sqrt N\le C^2+o(1)$ after division by $N$. For the part above $X$, partial summation bounds
$$
 W(N)-W(X)\le O_C((\log N)^{-1/2})+
 O_C\!\left(\int_X^N\frac{dt}{t\sqrt{\log t}}\right)
 =o(\sqrt{\log N}).
$$
Since $A(2N)=O_C(\sqrt{N/\log N})$, this remaining contribution divided by $N$ tends to zero. Let $C\downarrow U$.

Finally, Cilleruelo and Nathanson's Theorem 1.1 allows any prescribed $\omega(x)\to\infty$ and constructs a perfect set whose count at $x$ is at least $A(x/3)-\omega(x)$ for large $x$. Take $\omega(x)=\log(2+x)$. A positive lower critical density survives with at least the factor $1/\sqrt3$. Thus universal testing on perfect rulers suffices. Pre-existing work treats the upper endpoint and density transfer. The additional result here recovers critical density from this single mean of the lower endpoints. The stated equivalence is an ordinary mathematical argument. An independent replay verified (1) in 217,100 cases, covering all 668 Sidon subsets of $[0,12]$ and $0\le X\le N\le24$. The single-transform test and the sharp constants above were independently derived and checked. The [finite replay](check_weighted_endpoints.py) also checks all 16,700 partner identities and integer squared error bounds. Individual Lean components are being checked separately. [Cilleruelo and Nathanson, Combinatorica 28 (2008), Theorem 1.1](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/combinatorica.pdf) · [Erdős 1191](https://www.erdosproblems.com/1191) · [Erdős 1194](https://www.erdosproblems.com/1194).


## Recovering the critical density pointwise from the endpoint means

Write $R(N)=S_A(N)/N$ and $T(X)=\sum_{1\le n\le X}R(n)/n$. Then, uniformly in $A$ and integer $X\ge1$,
$$
 T(X)=W(X)^2+O(W(X)+1),\qquad W(X)=\sqrt{T(X)}+O(1).               \tag{3}
$$
To prove this, set $F(x)=W(x)-A(x)/\sqrt{1+x}$. Partial summation above shows that $F$ is absolutely continuous, including when $0\in A$. Almost everywhere
$$
 (F^2)'=\frac{A(x)W(x)}{(1+x)^{3/2}}-\frac{A(x)^2}{(1+x)^2}.
$$
The absolute size of the integral of the second term is $O(F(X))$, since $A(x)/\sqrt{1+x}$ is bounded uniformly. Also $W(X)^2-F(X)^2=O(W(X))$. In the first integral both counting functions in the numerator are constant on each $[n,n+1)$. Replacing the integral of its denominator there by $n^{-3/2}$ costs $O(n^{-5/2})$ for $n\ge1$. Since $A(n)=O(\sqrt n)$ and even the elementary interval bound gives $W(n)=O(\log(2+n))$, the total replacement error is bounded absolutely, including the endpoint cell. Now use (2) in the sum. Its total error is $O(\sum_{n\le X}A(n)n^{-3/2})=O(W(X)+1)$ by partial summation, or by integrating on these same cells. This proves the first identity; the second follows by factoring the difference of squares for $W(X)\ge1$ and increasing the absolute constant otherwise.

If $T(N)\to\infty$, then (2) and (3) recover the normalized population *at every sufficiently large integer*, from the weighted endpoint means alone:
$$
 A(N)\sqrt{\frac{\log N}N}
   =(1+o(1))\,\frac{R(N)}{\sqrt{T(N)/\log N}}.                       \tag{4}
$$
The relative error tends to zero even along thin subsequences. In particular $R(N)\to r\in(0,\infty)$ if and only if the critical population tends to $\sqrt r$. In the forward direction the harmonic average $T(N)/\log N$ tends to $r$; the converse follows from the limit statement at the start. If $0<\ell=\liminf R\le\limsup R=u<\infty$, (4) yields
$$
 \frac{\ell}{\sqrt u}\le L\le\sqrt\ell,\qquad
 \sqrt u\le U\le\frac u{\sqrt\ell}.
$$
Here the inner inequalities also follow from the earlier square bounds. Thus eventual upper and lower positive bounds on the endpoint means are equivalent to $0<L\le U<\infty$. This last equivalence applies to the canonical *bounded* dyadic profile branch of 1191(i), retaining the actual boundedness restriction in both directions.

Perfect rulers also suffice for this bounded-class statement. In §§2.2–2.6 of the Cilleruelo–Nathanson construction the output is contained in the union of $3B$ and pairs of marks starting at least at $4^k$ for each index $k$. Its count is at most $B(x/3)+O(\log(2+x))$. Combined with the lower bound of Theorem 1.1 with $\omega(x)=\log(2+x)$, this preserves a finite positive upper and lower critical range. The upper conclusion uses the construction as well as the stated theorem. [Cilleruelo and Nathanson, §§2.2–2.6](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/combinatorica.pdf).

## Why the exponent one half occurs

For $p>0$ replace $w_N(b)$ by $\lfloor(N/(1+b))^p\rfloor$ and denote the result by $S_{A,p}(N)$. If $p>1/2$ and $A$ is infinite, then
$$
 \lim_{N\to\infty}\frac{S_{A,p}(N)}{N^p A(N)}
     =\sum_{b\in A}(1+b)^{-p}.
$$
The series converges by $A(t)=O(\sqrt t)$. After division by $N^p$, the error from replacing the number of partners by $A(N)$ is $O(\sum_{b\in A, b\le N}(1+b)^{1/2-p})=o(A(N))$, since the per-mark bound tends to zero. The additional floor error is at most $A(N)^2/N^p=o(A(N))$. For $0<p<1/2$, partial summation gives $\sum_{b\le N, b\in A}(1+b)^{-p}=O_p(N^{1/2-p})$, hence $S_{A,p}(N)/N=O_p(A(2N)/\sqrt N)$. Its lower limit vanishes for every Sidon set by the classical Erdős thin-subsequence bound. The exponent $1/2$ is precisely the case where the endpoint transform recovers the disputed logarithmic threshold.

There is an exact limiting identity at the boundary as well. For infinite $A$,
$$
 \liminf_{N\to\infty}\frac{S_A(N)}{\sqrt N A(N)}
    =\sum_{b\in A}(1+b)^{-1/2}
$$
with values in $[0,\infty]$. Divergence follows from (2). If the series is finite, then $A(t)/\sqrt t\to0$: first bound the contribution of all but a fixed finite prefix by the series tail. Consequently rounding and the negative term $\sum_{b\in A,b\le N} A(b)/(1+b)^{1/2}$ are both $o(A(N))$ after normalizing the sum by $\sqrt N$. For rounding in the original partner sum use $A(N)A(2N)/\sqrt N$. The remaining term is nonnegative. Infinitely many integers $T$ satisfy $A(4T)\le3A(T)$, since otherwise iteration contradicts $A(t)=O(\sqrt t)$. For $T\le N\le2T$ the mean of the remaining term is at most
$$
 \frac{A(4T)}{T+1}\sum_{b\in A,b\le2T}\frac b{\sqrt{1+b}}
 \le \sqrt{2}A(4T)A(2T)/\sqrt T.
$$
Each upper mark belongs to at most $b$ integer windows $(N,N+b]$. Along the indicated $T$ the last display is $o(A(T))$. Some $N$ in each window attains this bound and $A(N)\ge A(T)$.

Finally the same natural statistic gives a companion to Erdős 1191(ii). Existence of a Sidon set with $A(N)\gg\sqrt N/(\log N)^c$ for some $c$ is equivalent to existence of a perfect set and integers $h,J\ge1$ such that $2^k\le k^h S_A(2^k)$ for every $k\ge J$. In one direction the published density transfer preserves any such lower bound, and one fixed lower mark contributes at least its weight times $A(N)-O(1)$. In the other direction monotonicity of $S_A$ gives the same inverse-log-power bound at all horizons up to a constant; (1) and $W(N)=O(\sqrt{\log N})$ give a Sidon lower bound with at most a further half power of the logarithm. This is an equivalence of open existence assertions.
