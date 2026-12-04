# All coefficients at a fixed center direction

Write $Q=\operatorname{lcm}(1,\ldots,k)/k$. A collision with increasing
centers $x=dq$, $y=dp$ gives a reduced coefficient pair $a,b$ with
$aF(y)=bF(x)$ and $ab\mid Q$. Here $F$ includes the positive and negative
offsets described in SCALE_WINDOW.md. The integer $W=Qa/b$ divides $Q^2$.
Conversely, for any positive divisor $W$ of $Q^2$, reducing $Q/W=b/a$
gives $ab\mid Q$. This follows prime by prime, because the exponents of
$Q/W$ lie between the negatives and positives of the exponents of $Q$.

On the positive domain $dq>h$ define
$$
 W(d)=Q F(dq)/F(dp),\qquad W_\infty=Qq^k/p^k.
$$
As the paired factors in SCALE_WINDOW.md show, $W(d)$ is strictly
increasing to $W_\infty$. In particular, no direction with
$p^k\ge Qq^k$ can occur: an integer $W$ must be positive and strictly
smaller than $W_\infty$. The two center coordinates must be odd at even
length, so $p,q,d$ must all be odd in that case.

Given an integer cutoff $D$, the early search checks every admissible
$d\le D$ from the first positive, disjoint pair onward. A prime $s>k$
can rule out equality whenever exactly one of the two interval products
has a factor $s$. This condition is tested using center residues modulo
$s$. For even lengths, $s$ is odd, so using doubled coordinates preserves
this test. Every early survivor is checked by direct arbitrary-precision
LCM of the two original intervals.

For $d>D$ the only possible integer coefficients are the divisors $W$
of $Q^2$ in the exact closed interval
$$
 \left[\left\lfloor\frac{QF(Dq)}{F(Dp)}\right\rfloor+1,\
       \left\lfloor\frac{Qq^k-1}{p^k}\right\rfloor\right].
$$
The integer cutoff controls computation time only. No unexamined range
of common scales remains.

## Two implementations for the infinite tail

The first script checks each integer in this interval for divisibility
into $Q^2$, and finds the possible integral scale for each coefficient by
monotonicity. It covers all eligible slopes $p/q\ge2$ with $q\le12$ for
$26\le k\le100$. It also includes some lower slopes when direct enumeration
of terminal integers is cheap.

The complementary script covers $1<p/q<2$. For large endpoint values it
splits the prime powers of $Q^2$ into two groups with disjoint prime
supports. In each group it generates every divisor up to the largest
interval endpoint. Every divisor of $Q^2$ inside an interval $[A,B]$
has a unique representation as a product $u v$ from the two groups.
For each sorted $u$, the exact valid range for $v$ is
$[\lceil A/u\rceil,\lfloor B/u\rfloor]$. Both bounds are monotonically
nonincreasing in $u$. The C++ helper therefore enumerates every product
using two decreasing indices into the sorted list of $v$ values. The
helper verifies that input endpoints fit in 128 unsigned bits, bounds
intermediate products by division before multiplication, and never forms
$Q^2$ in fixed-width arithmetic. The Python driver uses unbounded integers
and independently checks divisibility and interval membership for each
returned divisor.

For each divisor in this second script, let $r=p/q$,
$Y=(Q/W)/r^k>1$, and $J=(\sum_{j>0}j^2)(1-q^2/p^2)$. Since
$$
  k \le \sum_{i=0}^{k-1} Y^{i/k} \le kY,\qquad
  Y-1=(Y^{1/k}-1)\sum_{i=0}^{k-1}Y^{i/k},
$$
the scale window from SCALE_WINDOW.md implies the purely rational bounds
$$
  \frac{J}{Y-1}<d^2q^2\le\frac{JY}{Y-1}+h^2 .
$$
Indeed its quantity $V$ equals
$J\left(\sum_{i=0}^{k-1}Y^{i/k}\right)/(k(Y-1))$.
Every candidate scale from these rational endpoints is verified in the
original product equation and any equality is tested with exact LCMs.

Combining the two implementations for a given denominator limit covers
every primitive center direction up to that limit, every admissible common
scale and every possible coefficient ratio. The independent large-height
determinant-strip calculation uses a different division of the search
space, by coefficient first.

## Reproduction

Run from this directory using Python with SymPy and a C++17 compiler.
The program stores the hashes of both source scripts and the compiled
helper in its JSON receipt. The helper executable is a build product.

~~~sh
c++ -std=c++17 -O3 interval_divisors.cpp -o /tmp/jsp677_interval_divisors
python fixed_slope_v1.py --kmin 26 --kmax 100 --qmax 12 \
  --all-below-q 2 --out k26-100-slopes.json
python small_slopes_mitm.py --kmin 26 --kmax 100 --qmax 12 \
  --binary /tmp/jsp677_interval_divisors --out k26-100-q12-complement.json
python verify_fixed_slopes.py --binary /tmp/jsp677_interval_divisors
~~~
