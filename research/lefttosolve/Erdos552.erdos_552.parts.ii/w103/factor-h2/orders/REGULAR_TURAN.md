# The regular Turán number of the four-cycle

Write $\mathrm{rex}(n,C_4)$ for the largest number of edges of a regular
$n$-vertex graph with no four-cycle. Let $\mathrm{ex}(n,C_4)$ be the
corresponding maximum over all graphs. Tait and Timmons asked in Problem 1.6
whether the limsup of their ratio $\mathrm{ex}/\mathrm{rex}$ equals one.
Their Theorem 1.1 gives a lower bound with leading constant $1/(2\sqrt{6})$.
[Paper, Problems 1.5–1.6](https://arxiv.org/pdf/2005.02907)

## The implication from the finite construction

The finite construction in [PRIME_PARTIAL.md](PRIME_PARTIAL.md) realizes
every even degree $k\ge2$ at every order $(k+1)p\le n\le p^2$ for odd
primes $p$. Fix $n$, put $s=\lfloor\sqrt n\rfloor$, and take the least
prime $p>s$. The prime number theorem gives $p/s\to1$. Indeed, for each
fixed $\epsilon>0$, the difference $\pi((1+\epsilon)x)-\pi(x)$ is
asymptotic to $\epsilon x/\log x$, so every such interval contains a
prime for all sufficiently large $x$.

Set $t=\lfloor n/p\rfloor$ and take the largest even integer $k<t$.
For large $n$ this gives $k\ge2$, $(k+1)p\le n<p^2$, and
$t-2\le k\le t-1$. Since $p\sim\sqrt n$, we obtain
$k\sim\sqrt n$. The degree sum of the constructed graph gives
$\mathrm{rex}(n,C_4)\ge nk/2=(1/2-o(1))n^{3/2}$ at every sufficiently
large order, including odd orders.

For the upper bound, let a four-cycle-free graph have $e$ edges and vertex
degrees $d_v$. Each pair of vertices has at most one common neighbor, so
$\sum_v d_v(d_v-1)\le n(n-1)$. Cauchy–Schwarz gives
$4e^2/n-2e\le n(n-1)$ for $n>0$. Solving the quadratic yields
$e\le n(1+\sqrt{4n-3})/4$. Hence both extremal quantities have leading
term $n^{3/2}/2$, giving the ratio one in the question above.

## The cost of regularity at a specified order

Write $s=\lfloor\sqrt n\rfloor$. Given a prime $p>s$ with $3p\le n$,
put $k=2\lfloor(\lfloor n/p\rfloor-1)/2\rfloor$. The construction yields a
$k$-regular graph and the integer inequality $s\le k+(p-s)+2$.
Every $C_4$-free graph has at most $n(s+2)/2$ edges by the same
two-path count. Subtracting the regular graph's $nk/2$ edges gives

$$
0\le \mathrm{ex}(n,C_4)-\mathrm{rex}(n,C_4)
 \le \frac n2\bigl(p-s+4\bigr).
$$

For all sufficiently large $x$, Baker, Harman and Pintz give a prime in
$[x-x^{0.525},x]$. Apply this with $x=s+2s^{0.525}$. Then
$x-x^{0.525}>s$ for large $s$ and $p-s=O(s^{0.525})$. Thus the
edge cost of imposing regularity is $O(n^{101/80})$ at all large orders.
The short-interval estimate is an external theorem. The finite inequality
is the conclusion of `PrimeExtremalError.loss` after dividing both
directed edge counts by two. [Tait–Timmons, proof of Lemma 3.1](https://arxiv.org/pdf/2005.02907)

## Connection to the Erdős 552 order obstruction

For any proposed even degree $k\ge2$, a prime between $k+c+3$ and
$k+2c+1$, including the endpoints, covers the entire order band
$(k+c+1)^2\le n<(k+c+3)^2$. The upper bound for $n$ is at most $p^2$.
The lower bound follows from
$(k+1)(k+2c+1)+c^2=(k+c+1)^2$. An actual missing order in the band
therefore forces this interval to be prime-free. Prime-free intervals do
occur. These implications leave the existence of the missing orders
required by Erdős 552(ii) open.

The prime-power obstruction goes in a different direction. For each fixed $c$
there are arbitrarily large even $k$ for which no order in the entire band
admits a prime power $q$ with $(k+1)q\le n\le q^2$. For instance, at $k=138$,
$c=2$ the possible values of $q$ range from 141 to 147. Each has two coprime
factors greater than one. This rules out the single-field interval as a route
to these orders. The existence of graphs obtained by other means remains open.

## Verification

Lean 4.33.1 checked the finite construction in `PrimePartial.possible` and
the finite edge-count comparison in `TuranExtrema.ratio_squeeze`.
The latter defines and attains both finite maxima, proves the regular maximum
is eventually positive, and bounds their ratio between one and $1+1/d$ for
each positive integer $d$. It assumes the relative prime interval property.
`UnorderedCount.directed_twice` independently identifies the directed count
with twice the upper-triangle count, which counts each undirected edge once.
`FieldWindowCore.infinitely_many_uncovered_bands` and its degree-138 example
verify the prime-power obstruction. Axiom reports for these comparisons
use only `propext`, `Classical.choice`, and `Quot.sound`.
[Finite extremal receipt](../turan/turan-verification.json) · [Undirected edge-count receipt](../turan/literal-count-kernel.json) · [Field-order receipt](../turan/field-window-kernel.json)

The research workflow checks the ordinary mathlib graph definitions and
uses a separate mathlib revision with the prime number theorem for the
unconditional real limit. The graph construction and the classical prime
number theorem give the mathematical conclusion above. Research validation,
platform credit, and publication priority are separate questions.
