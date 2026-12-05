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

Finally, Cilleruelo and Nathanson's Theorem 1.1 allows any prescribed $\omega(x)\to\infty$ and constructs a perfect set whose count at $x$ is at least $A(x/3)-\omega(x)$ for large $x$. Take $\omega(x)=\log(2+x)$. A positive lower critical density survives with at least the factor $1/\sqrt3$. Thus universal testing on perfect rulers suffices. Pre-existing work treats the upper endpoint and density transfer. The additional result here recovers critical density from this single mean of the lower endpoints. The stated equivalence is an ordinary mathematical argument. An independent replay verified (1) in 217,100 cases, covering all 668 Sidon subsets of $[0,12]$ and $0\le X\le N\le24$. The single-transform test and the sharp constants above were independently derived and checked. Individual Lean components are being checked separately. [Cilleruelo and Nathanson, Combinatorica 28 (2008), Theorem 1.1](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/combinatorica.pdf) · [Erdős 1191](https://www.erdosproblems.com/1191) · [Erdős 1194](https://www.erdosproblems.com/1194).
