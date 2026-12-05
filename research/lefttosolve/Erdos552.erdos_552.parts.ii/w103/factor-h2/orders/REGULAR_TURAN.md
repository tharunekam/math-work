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

## Connection to the Erdős 552 order obstruction

For any proposed even degree $k\ge2$, a prime between $k+c+3$ and
$k+2c+1$, including the endpoints, covers the entire order band
$(k+c+1)^2\le n<(k+c+3)^2$. The upper bound for $n$ is at most $p^2$.
The lower bound follows from
$(k+1)(k+2c+1)+c^2=(k+c+1)^2$. An actual missing order in the band
therefore forces this interval to be prime-free. Prime-free intervals do
occur. These implications leave the existence of the missing orders
required by Erdős 552(ii) open.

## Formal scope

Lean 4.33.1 accepted the finite construction in `PrimePartial.possible`.
Its axiom report lists `propext`, `Classical.choice`, and `Quot.sound`.
The proved `TruncatedOrders.asymptotic_degree` supplies the integer degree
estimate at all large orders from the relative prime interval property.
The analytic limit argument above invokes the classical prime number theorem.
This research record makes no claim of priority or platform acceptance for
Problem 1.6.
