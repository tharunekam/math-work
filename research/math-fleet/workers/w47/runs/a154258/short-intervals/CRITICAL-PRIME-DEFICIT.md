# The scale of the least prime deficit in Sun's problem

Fix $0<\delta<1$. Let $X^{0.525}\le H\le X$, let $R_0\le R\le X^\delta$, and put $K=\log R$, $L=\log X$, and $\mu=K^2/L$. For either input parity, let $A$ count integers $n\in(X,X+H]$ admitting a valid representation $n=p+F_s+F_t^2$ with $n-p\le R$. For sufficiently large absolute $R_0$ and sufficiently large $X$,
$$
             A\asymp H\,\frac{\mu}{1+\mu}.
$$
The constants are uniform in $R,H,X$ under these conditions. In particular, a positive fraction of the inputs of *each* parity have an admissible prime within $\exp(\sqrt{\log X})$ in every such interval. If $\log R=o(\sqrt{\log X})$, the represented fraction tends to zero and all but an $O(\mu)$ fraction of those counted by $A$ have exactly one distinct admissible prime within the cutoff. Uniqueness here counts prime values; a prime may have two Fibonacci descriptions.

When $\mu\ge1$, at least $cH$ of the inputs of each parity admit a matching of at least $c\mu$ distinct primes with deficit at most $R$. In this matching the linear indices are pairwise distinct, the square indices are pairwise distinct, and all the indices exceed $c\log R$. When $\mu\le1$, at least $cH\mu$ inputs of each parity have at least one witness in that same index range. One can further require a deficit between $R^\eta$ and $R$ for arbitrary fixed $0\le\eta<1$, with constants allowed to depend on $\eta$.

## The four-index arithmetic estimate

For any $N\ge2$ consider shifts $u_{i,j}=F_i+F_j^2$ with $2\le i,j\le N$. Write
$$
 \mathfrak S(h)=\prod_{\ell>2,\,\ell\mid h}\frac{\ell-1}{\ell-2}\quad(h\ne0).
$$
Then
$$
 \sum_{\substack{i,j,k,l\le N\\i,j,k,l\ge2\\u_{i,j}\ne u_{k,l}}}
 \mathfrak S(|u_{i,j}-u_{k,l}|)\ll N^4 .
$$
This estimate includes pairs that share neither index. To prove it, replace the product by a constant times $\prod_{\ell\mid h}(1+1/\ell)$. The ratios differ from 1 by $O(1/\ell^2)$. Expand over squarefree divisors $d$ of $h$. All nonzero differences have absolute value at most $\exp(CN)$.

Let $T(p)$ be the Fibonacci state period modulo $p$. Every residue of $F_i$ occurs at most four times per period for odd $p\ne5$. Over the quadratic splitting field let $\alpha,\beta=-\alpha^{-1}$ be the Binet roots. On either index parity prescribing $F_i$ gives a quadratic equation in $\alpha^i$. The state period is $\operatorname{lcm}(\operatorname{ord}\alpha,2)$, and a fixed value of $\alpha^i$ occurs at most once on a fixed parity within this period. For $2$ and $5$ a larger absolute constant suffices.

For squarefree $d>1$ take a prime factor with largest period $T(d)=\max_{p\mid d}T(p)$. Fixing $j,k,l$ prescribes the residue of $F_i$ modulo this prime. The number of tuples satisfying the divisibility condition is therefore at most $CN^3(1+N/T(d))$, even if zero differences are included on the upper-bound side. Summing the first term against $1/d$ for $d\le\exp(CN)$ gives $O(N^4)$. The second term is $O(N^4)$ because
$$
 \sum_{d>1}\frac{\mu_{\rm Mob}(d)^2}{d\,T(d)}<\infty .
$$
Indeed all primes with $T(p)\le y$ divide $\prod_{1\le j\le y}F_j$, whose logarithm is $O(y^2)$. There are $O(y^2)$ such primes. By comparison with the first $O(y^2)$ primes and Mertens' theorem, their product $\prod(1+1/p)$ is $O(\log(2y))$. Partial summation gives convergence. The $d=1$ term is immediate. The identical proof for just two indices and the differences $F_i^e-F_k^e$, $e=1,2$, costs $O(N^2)$ because the squared value has at most twice as many preimages. [Earlier two-index proof](../index-obstructions/ARBITRARY-DEEP-INDICES.md)

## Counting at all cutoffs

Use the separated Fibonacci rectangle from the short-interval theorem at scale $R$ in place of $X$. Its $\asymp K^2$ shifts are distinct, have the required parity, lie between $R^\eta$ and $R$, and use index sets of size $\asymp K$. Each shifted interval starts at $X-u\sim X$, and Baker–Harman–Pintz gives $\gg H/L$ genuine prime incidences per shift, including at the endpoint $H=X^{0.525}$. Write $E_n$ for the number of rectangle edges. Then $\sum_n E_n\gg H\mu$. A uniform interval upper-bound sieve also gives $\sum_n E_n\ll H\mu$. The same upper bound holds for all distinct admissible shifts at most $R$, since they have indices $O(K)$. [Short-interval lower bound and sieve details](SHORT-INTERVAL-MATCHINGS.md)

The two-form sieve and the four-index estimate give
$$
 \sum_n E_n(E_n-1)\ll HK^4/L^2=H\mu^2 .
$$
The same bound holds if $E_n$ counts all distinct eligible shifts below the cutoff: choose one pair of indices for each shift and retain only distinct shifts in the sum. This counts possible pairs of different prime values for a fixed $n$. Consequently $\sum_n E_n^2\ll H(\mu+\mu^2)$. The second-moment inequality applied to the rectangle gives $\#\{E_n>0\}\gg H\mu/(1+\mu)$. The trivial bound $O(H)$ and the first-moment upper bound give the matching upper estimate for $A$. When $\mu=o(1)$, the pair estimate shows that only $O(H\mu^2)$ inputs have two or more distinct prime summands below the cutoff.

For $\mu\ge1$, the same first two moments give a constant fraction with $E_n\gg\mu$. Let $B_n$ denote the sum of squared vertex degrees in both index classes. The diagonal contributes $O(HK^2/L)$ to its sum. Shared-row and shared-column off-diagonals cost $O(HK^3/L^2)$ by the two-index estimates. Thus $\sum B_n\ll H\mu(1+K/L)\ll H\mu$. By Markov, discarding the inputs with $B_n>D\mu$ removes an arbitrarily small fixed fraction when $D$ is sufficiently large. On the remaining good inputs, the matching bound $E_n^2\le2V_nB_n$ gives $V_n\gg\mu$. When $\mu\le1$ a single edge already supplies the required matching. These arguments count actual prime witnesses.

## Two consequences for the least deficit

For fixed $0\le\eta<\theta\le1$, the short-interval theorem gives a fraction $\beta>0$ of each interval supporting logarithmically many disjoint witnesses with deficits between $n^\eta$ and $n^\theta$. Put $R=\exp(\epsilon\sqrt{\log X})$. The upper bound for $A$ is at most $C\epsilon^2H$. Choosing $\epsilon$ with $C\epsilon^2<\beta/2$ leaves a positive fraction of inputs with all prime deficits greater than this $R$, while retaining the stated matching. Since $n\le2X$, a smaller absolute multiple of $\epsilon$ gives the same lower bound written using $\sqrt{\log n}$. Together with the critical-scale lower estimate above, this places the first-witness transition at a stretched exponential scale in the precise population sense proved here.

There is also an asymptotic with leading constant on dyadic intervals. Suppose $H=X$, $R\to\infty$ and $\log R=o(\sqrt{\log X})$. For each parity separately,
$$
 A \sim \frac{2}{9(\log\varphi)^2}\,\frac{X(\log R)^2}{\log X},
 \qquad \varphi=(1+\sqrt5)/2 .
$$
The rectangle of all positive indices with $F_s,F_t^2\le R$ has side lengths $K/\log\varphi+O(1)$ and $K/(2\log\varphi)+O(1)$. Replacing $R$ by $R/2$ in both individual bounds changes the count by $O(K)$ and puts the whole smaller rectangle under the sum cutoff. For an even input exactly one Fibonacci term is odd, and for an odd input both terms are odd. In either case $4/9$ of index pairs have the required parity up to $O(K)$ boundary error. The complete shift collision classification has $O(K)$ repeated values at this height. Hence the number of distinct eligible shifts has the leading coefficient in the display. The ordinary prime number theorem gives $(1+o(1))X/\log X$ primes per shifted dyadic interval, uniformly in these $u\le R=o(X)$. The error from double counting is $O(H\mu^2)=o(H\mu)$ by the factorial moment above. [Collision theorem and checker](../shift-collisions/formal/README.md)

These are mathematical statements using the published short-interval prime theorem and upper-bound sieve. The individual-input Sun conjecture stays open.
