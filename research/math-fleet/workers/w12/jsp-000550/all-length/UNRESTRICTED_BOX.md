# An unrestricted finite exclusion and global location bounds

Let $M(n,k)=\operatorname{lcm}(n+1,\ldots,n+k)$, with $n\ge0$,
$k\ge1$, and $m\ge n+k$.

**Finite result.** For every $m<2,898,242$, $M(n,k)\ne M(m,k)$.
This covers every disjoint interval pair in that range, with no
restriction on the earlier start, the length, the slope or the
coefficient ratio.

**Global consequences.** Every hypothetical collision satisfies
$m>24,000k$ and $m-n>9k$. Writing $c_n=n+(k+1)/2$ and
$c_m=m+(k+1)/2$, it must also satisfy
$|c_m-2c_n|>3.4(k-1)$. These conditions apply to every length,
including lengths greater than those explicitly reached by the finite
search. They leave many possible configurations outside the exclusion.

## Two complete finite checks

Write $B=2,898,242$. For each $1\le m<B$, let $s$ be the first prime
strictly greater than $m$. For $k\ge s-m$, the later block contains
$s$, while every earlier term is at most $m$. Also $k\le m$ by
disjointness. Across the finite range, only 32,119,508 pairs $(m,k)$
survive these tests; their largest length is 147. Singletons are
immediate from $n+1<m+1$.

The first program computes the three largest powers of distinct primes
among the prime factorizations of the later entries, taking the
maximal power at each prime. Fewer than three distinct primes are
represented by padding with powers of value 1. If the largest retained
power $u$ exceeds $m$, equality is impossible. Otherwise an earlier
start $n$ must place a multiple $a$ of $u$ in $[n+1,n+k]$. For
$u>k$, enumerate the starts in
$$
 [a-k,a-1]\cap[0,m-k],\qquad u\mid a,\quad 1\le a\le m .
$$
These ranges are pairwise disjoint. If $u\le k$, directly try all
earlier starts. When the second largest retained power $v$ exceeds $k$,
intersect every range $[l,h]$ with $[b-k,b-1]$ for each multiple
$b$ of $v$ between $l+1$ and $h+k$. Each resulting range is tested
for a multiple of the third retained power. These are necessary tests,
so every collision appears among the survivors.

For every survivor the program factors the original terms. A prime
power $z$ occurs in a length-$k$ block starting after $n$ exactly when
$\lfloor(n+k)/z\rfloor>\lfloor n/z\rfloor$. The corresponding
two-way divisibility test is equivalent to equality of the two LCMs.
In the full run, all 49,843,313 survivors failed right-to-left
divisibility.

The second program uses a different necessary condition. Fix $k$ and
assign each prime power $z>k$ a deterministic 64-bit weight $w(z)$.
Use the sum of $w(z)$ over occupied powers, modulo $2^{64}$, as a
fingerprint. Equal LCMs have identical occupied powers and hence
identical fingerprints. Each $z>k$ occurs in at most one block entry,
so the sums can be updated by subtracting weights of the departing
entry and adding those of the arriving entry. Powers $z\le k$ occur
in every positive length-$k$ block and can be omitted. As $k$
increases, the implementation removes newly ineligible powers from
the term-weight array.

For each fingerprint the program records the largest eligible later
start carrying it. For each earlier start $n$, any disjoint equal
fingerprint would make that recorded largest start at least $n+k$.
The check stored 29,431,256 later fingerprints for $k\ge2$ and made
423,132,455 earlier-start lookups. **There were zero disjoint
fingerprint matches.** This is an exact one-way implication. There
is no probabilistic assumption about collisions of the weights or of
the modulo-$2^{64}$ sum.

A third, direct check at all $m<160$ uses arbitrary-precision LCMs,
exhausts all earlier starts, and reproduces the prime-free counts in
both programs. It also compares the fingerprint as computed from the
original LCM with that computed from the individual terms and recovers
an overlapping positive-control pair. Full counts and executable/source
hashes are in unrestricted-all-lengths.json.

## Why $m>24,000k$ follows at every height

The exact finite result handles $m<B$. For $m\ge B$, Trudgian's
Corollary 2 puts a prime in the closed interval
$[x,x+x/(111\log^2x)]$ at $x=m+1$.
Set $L=111(74/5)^2$. The rational checks give $e^{74/5}< B$,
$L>24,000$, and $1+(B+1)/L<B/24,000$. Increasing $B$ to $m$ only
increases the last inequality's margin, so the prime is strictly
above $m$ and less than $m+m/24,000$. If $k\ge m/24,000$, this
prime lies in the later block and exceeds the entire earlier block.
Thus every hypothetical equality has $m/k>24,000$.

## The gap between the starts

Assume a collision and write $g=m-n$. Every prime power dividing a later
entry $m+j$ divides some earlier entry $n+i$, hence divides the positive
integer $g+j-i\le g+k-1$. The common LCM divides
$\lambda_{g+k-1}=\operatorname{lcm}(1,\ldots,g+k-1)$.
For $k\ge2$, the product-to-LCM defect divides $(k-1)!$, as in
DENOMINATOR_SIX.md. The arithmetic-geometric mean gives
$(k-1)!\le(k/2)^{k-1}\le(k/2)^k$. Consequently
$$
  (2m/k)^k<M(m,k)\le\lambda_{g+k-1}<\exp(c(g+k-1)),
  \qquad c=1.03883,
$$
using Rosser and Schoenfeld, Theorem 12. With $m/k>24,000$ and
$e^{10c}<48,000$, this implies $g>9k+1$, in particular $g>9k$.
Length 1 has no collision.

## A strip around any prescribed rational direction

Let $u\ge2,v\ge1$ be coprime, independently of the actual center ratio.
Keep the later entries $T$ not divisible by $u$. Each prime power in a
kept $T$ must divide some earlier entry $N$, and hence the nonzero
integer $vT-uN$. Nonzeroness follows from $u\nmid vT$. This time
$$
 |vT-uN|\le H=|v c_m-u c_n|+(u+v)(k-1)/2 .
$$
The retained-set deficit and cardinality arguments of DENOMINATOR_SIX.md
apply with $p=u$. They give
$$
 \frac{|v c_m-u c_n|}{k-1}
 >
 \frac{u-1}{cu}\log\left(\frac{2u m}{(u+1)k}\right)
 -\frac{u+v}{2}
$$
whenever the logarithm on the right is positive, as it is here by
$m/k>24,000$. For $(u,v)=(2,1)$, the logarithm exceeds $\log(32,000)$.
The exact series bound $e^{2c(3.4+1.5)}<32,000$ yields the stated
strip exclusion. This adds configurations with arbitrarily large
reduced center denominator.

~~~sh
c++ -std=c++17 -O3 unrestricted_box.cpp -o /tmp/jsp677_unrestricted_box
c++ -std=c++17 -O3 unrestricted_fingerprint.cpp -o /tmp/jsp677_unrestricted_fingerprint
python unrestricted_certificate.py --powers /tmp/jsp677_unrestricted_box \
  --fingerprint /tmp/jsp677_unrestricted_fingerprint --out unrestricted-all-lengths.json
~~~

* T. S. Trudgian, *Updating the error term in the prime number theorem*,
  Ramanujan J. 39 (2016), 225–234, Corollary 2.
  https://doi.org/10.1007/s11139-014-9656-6
* J. B. Rosser and L. Schoenfeld, *Approximate formulas for some functions
  of prime numbers*, Illinois J. Math. 6 (1962), 64–94, Theorem 12.
  https://doi.org/10.1215/ijm/1255631807
