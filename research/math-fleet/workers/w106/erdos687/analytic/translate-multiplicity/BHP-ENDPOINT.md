# The unit-coefficient forward short-interval child

The exact catalog target R3.H2.R1.H1 asks for a prime $p>n$ with $(p-n)^{40}\le n^{21}$ for every sufficiently large natural $n$. Baker, Harman and Pintz prove a stronger forward bound directly. At the bottom of their final proof, immediately before the Appendix on p. 562, they obtain
$$
\pi(x+x^{0.525})-\pi(x)\ \ge\ 0.09\,x^{0.525}/\log x
$$
for all sufficiently large $x$. Set $x=n$. Positivity gives $n<p\le n+n^{21/40}$, and raising the resulting inequality to the fortieth power gives the exact integer bound. No rounding or interval chaining is required. This is a published result, so this child supplies a bridge to classical work. An original formal implementation of the analytic theorem would require substantially more than this endpoint observation. [Baker, Harman and Pintz, *The difference between consecutive primes, II*, p. 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31)

Their backward existence statement alone does not make the direct substitution $x=n+n^a$ yield the same forward coefficient for $a=21/40$. The left endpoint becomes
$$
n+n^a-(n+n^a)^a=n-a n^{2a-1}+O(n^{3a-2}).
$$
The backward window therefore includes about $a n^{1/20}$ integer sites at or below $n$. Existence alone allows a witness in the excess sites. A backward *count* of order $n^a/\log n$ would also suffice, since it exceeds the excess-site count. Alternatively, a fixed smaller exponent would absorb the overshoot, but the cited final display already settles the precise endpoint.

Even chaining the backward existence property at arbitrary real arguments does not repair the coefficient on its own. To see this formally, construct a sequence of integers, taking $u_1$ sufficiently large and then setting
$$
 u_{j+1}=u_j+\left\lfloor u_j^a+\tfrac a2u_j^{2a-1}\right\rfloor .
$$
Its gap $g_j$ eventually exceeds $u_j^a$ because $2a-1>0$. On the other hand $(u_j+g_j)^a=u_j^a+a u_j^{2a-1}+o(u_j^{2a-1})$, so $g_j<(u_j+g_j)^a$. The function $t-t^a$ is increasing for large $t$. Every $t$ between $u_j$ and $u_{j+1}$ therefore has $t-t^a<u_j\le t$, until $u_{j+1}$ itself becomes available. All sufficiently large backward windows contain a sequence element, while the forward window at each $u_j$ misses the next element. This tests only information conveyed by an existence bound. The primary source's quantitative prime count settles the actual prime case.
