# A common-multiple bound of one hundred million

For six distinct positive inputs on a positive primitive chart, the least common multiple of the six positive ordinates exceeds \(10^8\). The [previous exact interpolation](FourLargeOrdinates.md) covers common multiples through 24000000. Here the same four ordinates greater than one million are used on the remaining interval, and a shared estimate for all their inputs reduces the interpolation count.

Write \(r_1=1/a,r_2=1/b,r_3=1/c\), \(\mu=(r_1+r_2+r_3)/3\), and \(G(x)=(\prod(x+r_i))^{1/3}\). The strict ordering gives \(0<\mu\le11/18\). Put \(\delta(x)=x+\mu-G(x)>0\). Its numerator after rationalizing the cube roots is
\[
 (x+\mu)^3-G(x)^3
   =(3\mu^2-\textstyle\sum_{i<j}r_ir_j)x+\mu^3-r_1r_2r_3\le x+1.
\]
The first coefficient is half the sum of the three squared differences. It is at most one for three numbers in the unit interval (if the extreme gap is \(v\), the sum of the other two squared gaps is at most \(v^2\)). The denominator of the difference of cube roots exceeds \(3x^2\). Thus \(0<\delta(x)<1/x\) for positive integral \(x\). The derivative \(G'(x)\) exceeds one by strict AM–GM of the three reciprocals \(1/(x+r_i)\), so \(\delta\) strictly decreases.

For ordered candidate ordinates \(T/j<T/q\), put \(\rho=(j/q)^{2/3}\). Their abscissas \(x<u\) satisfy
\[
 0<\rho x+(\rho-1)\mu-u
    =\rho\delta(x)-\delta(u)<\rho/x.
\]
All three larger ordinates in a quadruple have the same \(\mu\). The verifier encloses it with an integer bucket \(z=\lfloor10^5\mu\rfloor\). With \(R=10^7\) and \(w=\lfloor R\rho\rfloor\), it uses the inclusive bounds
\[
 \left\lfloor10^5\frac{Ru-(w+1)x}{w+1-R}\right\rfloor
 \le z\le
 \left\lfloor10^5\frac{Ru-wx+\lceil w/x\rceil}{w-R}\right\rfloor .
\]
These follow by bounding the lower ratio \((u-\rho x)/(\rho-1)\) and the upper ratio \((u-\rho x+\rho/x)/(\rho-1)\), both decreasing with \(\rho\) for these inputs. The source fixes \(w\) with two arbitrary-precision integer cube comparisons. Ordinary integer multiplications inside the candidate range fit the exact integer representation (the largest cubic comparison is bounded by \((10^8)^2/6\) plus its rounding margin, below \(2^{53}\)). The other divisions use integer numerators below \(2^{52}\) in magnitude. A nonintegral quotient differs from an integer by at least the reciprocal of its denominator, greater than its binary64 rounding error. The interval endpoints are rounded outward by the enclosing bucket.

For every \(4\le j\le99\), choose the least ordinate and bound its input by \(x<((10^8/j)^2/6)^{1/3}\). Enumerate all individual integral higher inputs using the strict cube inequalities in the earlier proof. Sort their nonempty bucket intervals by lower endpoint. At each lower endpoint the active list contains exactly those preceding intervals whose upper endpoints still reach it. Three intervals with distinct divisors can have a common bucket only if they occur together at one such step. Restoring the order of the three ordinates and testing strict input order gives 14672632 complete quadruples for exact cubic interpolation. There were 32715511 individual coordinates and 15475616 triples of overlapping intervals with distinct complementary divisors. Exactly 6800 interpolations gave positive integral \(T^2\) and 1178 yielded a square. None yielded a common multiple in the remaining interval divisible by all four denominators.

Run `node verify-common-mean-gap.mjs` next to its per-divisor receipt to reproduce the complete extension.
