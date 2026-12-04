# All interval lengths at reduced center denominator at most six

**Theorem.** Write $M(n,k)=\operatorname{lcm}(n+1,\ldots,n+k)$.
For $k>0$ and $0\le n$ with $m\ge n+k$, reduce the ratio of the
interval centers as
$$
 \frac{2m+k+1}{2n+k+1}=\frac pq,\qquad (p,q)=1.
$$
If $q\le6$, then $M(n,k)\ne M(m,k)$. The interval length and the
common factor of the centers are unrestricted.

The proof combines a uniform upper bound on the later start at a given
slope, a published explicit prime-in-an-interval theorem, and an exact
finite computation. More generally the same argument gives an effective
finite bound on all three variables at every fixed denominator.

## The center ratio

Let $\lambda_k=\operatorname{lcm}(1,\ldots,k)$, and let $P(n,k)$
be the product of the interval entries. For $k=1$ the result is immediate.
For $k\ge2$, put $D(n,k)=P(n,k)/M(n,k)$. The classical defect bounds
are $k!/\lambda_k\mid D(n,k)\mid(k-1)!$. For each prime power $\ell^u$,
if $c_u$ interval entries are divisible by it, the contribution to
$v_\ell(D)$ is $\max(c_u-1,0)$. The counts satisfy
$\lfloor k/\ell^u\rfloor\le c_u\le\lceil k/\ell^u\rceil$,
which gives both bounds upon summing, since
$\lceil k/\ell^u\rceil-1=\lfloor(k-1)/\ell^u\rfloor$.

Assume equal LCMs. Then $P(m,k)/P(n,k)=D(m,k)/D(n,k)\le\lambda_k/k$.
Pair offsets equidistant from the center: for $Y/X=r=p/q>1$, each
nonzero offset pair satisfies $(Y^2-j^2)/(X^2-j^2)>r^2$, and the
unpaired central factor, when present, contributes $r$. Thus
$$
  1<r<(\lambda_k/k)^{1/k}<\exp(c),\qquad c=1.03883.
$$
The last step uses Rosser and Schoenfeld's bound
$\log\lambda_k=\psi(k)<ck$. In particular $r<3$.

## A bound on the later start for every reduced slope

In the later block keep all entries $B=m+j$ with $1\le j\le k$ and
$p\nmid B$. Let $t$ be their number and let $A$ be their LCM.
For any prime power dividing a kept $B$, equality of LCMs puts the same
prime power in some earlier term $N=n+i$. It must divide the integer
$qB-pN$, which is nonzero since $p\nmid qB$. Using the center relation
gives
$$
 |qB-pN|=\left|q\left(j-\frac{k+1}2\right)
                 -p\left(i-\frac{k+1}2\right)\right|
 \le H=\frac{(p+q)(k-1)}2 .
$$
Thus $A\mid\lambda_{\lfloor H\rfloor}$, in particular $A<e^{cH}$.

Let $f=\lfloor k/p\rfloor$. The product of the kept terms divided
by $A$ divides $(k-1)!/f!$. Indeed, for any prime power $s^u$, the count
of kept multiples of $s^u$ is at most
$\lceil k/s^u\rceil-\lfloor k/(p s^u)\rfloor$, because every multiple of
$p s^u$ in the interval has been removed. This remains valid when $s\mid p$.
The upper bound minus one is nonnegative and equals
$\lfloor(k-1)/s^u\rfloor-\lfloor f/s^u\rfloor$. Summing the excess over
one for each nonempty level proves the divisibility.

There are $t\ge k-\lceil k/p\rceil\ge (p-1)(k-1)/p$ kept terms. The
factorial quotient has $k-1-f\le t$ factors, of average
$(k+f)/2\le k(p+1)/(2p)$ when the quotient is nonempty.
This last bound is at least one for $k\ge2$, covering the empty product
as well. The arithmetic-geometric mean inequality now gives
$$
 m^t<\prod B \le A\,\frac{(k-1)!}{f!}
   < e^{cH}\left(\frac{k(p+1)}{2p}\right)^t .
$$
Consequently every hypothetical collision satisfies the following bound:
$$
 \boxed{\quad\frac{m}{k}
   < \frac{p+1}{2p}
        \exp\left(\frac{c(p+q)p}{2(p-1)}\right).\quad}
$$

## The large-start range

For $q\le6$, enumerate the coprime integers $q<p<3q$ and discard
$p/q\ge\exp(c)$. For each possible direction the bound above is less
than $24,000$. The largest integer obtained by rounding the upper
bounds upwards is $23,677$ at $p/q=13/6$. The other putative large
numerator $17$ at $q=6$ is excluded by $\exp(c)<17/6$.

All the numerical comparisons use rational numbers. To bound $e^z$
from above for the positive arguments in this proof, use the terms
through degree 80 and the geometric bound on the tail
$$
 e^z\le \sum_{j=0}^{80}\frac{z^j}{j!}
        +\frac{z^{81}}{81!}\frac{1}{1-z/82}.
$$
The checker also verifies $e^{74/5}<2,898,242$ and
$111(74/5)^2>24,000$.

Trudgian's Corollary 2 places a prime in the closed interval
$[x,x+x/(111\log^2x)]$ for $x\ge2,898,242$. Apply it at $x=m+1$,
so the prime is strictly larger than $m$. Write $L=111(74/5)^2$ and
$B=2,898,242$. The exact inequality $1+(B+1)/L < B/24,000$ is checked
in the certificate. The difference between the right and left sides
increases as $B$ is replaced by $m\ge B$, because $L>24,000$. Hence
$$
 1+\frac{m+1}{111\log^2(m+1)}
   <1+\frac{m+1}{L}<\frac{m}{24,000}<k .
$$
The prime belongs to the later block and exceeds every earlier entry
because $n+k\le m$, contradicting equal LCMs.

## The finite range

For $1\le m<2,898,242$, sieve the smallest prime factors through
$2\cdot2,898,242$ and find the first prime strictly after $m$.
If it is $s$, every $k\ge s-m$ has a later prime greater than every
earlier entry. Only $1\le k<s-m$ with $k\le m$ need checking.

For every remaining $m,k$, enumerate the coprime $p,q$ with $q\le6$
and $q<p<3q$. The uniquely possible earlier doubled center is
$q(2m+k+1)/p$. Keep it when it gives an integral $n\ge0$ and
$n+k\le m$. To check whether an interval's LCM divides the other,
factor each of its entries with the smallest-prime-factor sieve.
For each maximal prime power $v$ of that term, an interval starting at
$u+1$ contains a multiple of $v$ exactly when
$\lfloor(u+k)/v\rfloor>\lfloor u/v\rfloor$. The two LCMs agree
exactly when every such prime power is present in both directions.

The complete run considered 32,119,508 prime-free $(m,k)$ pairs; the
largest remaining $k$ was 147. All 71,757,951 eligible center pairs failed the
right-to-left divisibility test, so no witness survived. The receipt
contains counts for each denominator. An independent direct enumeration
of every disjoint $n,m,k$ with $m<200$ recomputed the original LCMs
and matched the finite check's per-denominator counts in both directions.

To reproduce from this directory:

~~~sh
c++ -std=c++17 -O3 small_denominator_box.cpp -o /tmp/jsp677_small_denominator_box
python denominator_six_certificate.py --binary /tmp/jsp677_small_denominator_box \
  --out q6-all-lengths.json
~~~

## All bounded denominators give effective finite regions

For arbitrary reduced $p/q$, use $p<3q$ and $p/(p-1)\le(q+1)/q$
in the boxed inequality to get
$$
   m/k<\exp(2c(q+1)).
$$
If also $m\ge2,898,242$, the absence of a later prime implies
$111\log^2m<m/k$, by the same theorem of Trudgian. For the closed lower endpoint, let
$P$ be the least prime strictly after $m$. Applying the theorem at
$x=m+1/j$ gives $P\le x+x/(111\log^2x)$ for every $j\ge1$, and
continuity yields $P\le m+m/(111\log^2m)$. Thus
$\log m<\exp(c(q+1))/\sqrt{111}$. For each fixed denominator bound
these are finite, effective bounds on $m$, $k\le m$ and $n<m$.

A further asymptotic consequence follows from Baker, Harman and Pintz.
For all sufficiently large $m$, their short-interval prime theorem
gives a prime in $(m,m+2m^{0.525}]$. For the version stated with a
backward interval, apply it at $x=m+2m^{0.525}$; for large $m$,
$x-x^{0.525}>m$. Consequently $k<2m^{0.525}$ at a hypothetical
collision. Combining this with the last upper bound for $m/k$ gives
$$
 q>\frac{0.475\log m-\log 2}{2c}-1
$$
for sufficiently large $m$. This consequence does not supply a
global upper bound on the reduced denominator.

* J. B. Rosser and L. Schoenfeld, *Approximate formulas for some
  functions of prime numbers*, Illinois J. Math. 6 (1962), 64–94,
  Theorem 12, p. 71. https://doi.org/10.1215/ijm/1255631807
* T. S. Trudgian, *Updating the error term in the prime number theorem*,
  Ramanujan J. 39 (2016), 225–234, Corollary 2.
  https://doi.org/10.1007/s11139-014-9656-6
* R. C. Baker, G. Harman and J. Pintz, *The difference between
  consecutive primes, II*, Proc. Lond. Math. Soc. 83 (2001), 532–562.
  https://doi.org/10.1112/plms/83.3.532
