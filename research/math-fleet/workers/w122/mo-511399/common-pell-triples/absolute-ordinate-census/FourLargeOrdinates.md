# A lower bound on the common denominator of six ordinates

Any six distinct positive marked inputs on a primitive triple have
\[
 \operatorname{lcm}(y_1,\ldots,y_6)>24,000,000.
\]
In particular every integral reciprocal presentation of the six has gap \(D=k_0-n_0>24,000,000\), since every ordinate divides this gap.

The [complete 319-chart calculation](ThreeSmallOrdinates.md) establishes that at least four of these six ordinates exceed one million. Let \(T\) be any positive common multiple and suppose \(T\le24,000,000\). Write four of the large ordinates in increasing order as \(T/j,T/k,T/h,T/i\). Their complementary divisors satisfy \(1\le i<h<k<j\le23\), and \(T>10^6j\). At the first ordinate let the input be \(x\). Since \(abc\ge6\) and \(6x^3<F(x)\), we have \(x<((T/j)^2/6)^{1/3}\).

For an ordinate \(T/q\) with \(q<j\), put \(\rho=(j/q)^{2/3}\) and write its input as \(u\). Each of the three quotients \((u+1/a)/(x+1/a)\) and its analogues is less than \(u/x\) and at least \((u+1)/(x+1)\). At least one of the three lower comparisons is strict. Taking the geometric mean gives
\[
 \rho x<u<\rho(x+1)-1.
\]
Both endpoint tests can be made using cubes of positive integers. The implementation checks that every comparison is in the exact integer range of the numerical representation, and corrects the initial cube-root approximation before enumerating any coordinates.

For each increasing quadruple of candidate inputs \(s_0,s_1,s_2,s_3\), the cubic interpolating these ordinate squares is unique. Its constant term yields
\[
 1=T^2\sum_{r=0}^3 q_r^{-2}\prod_{m\ne r}\frac{-s_m}{s_r-s_m},
 \qquad(q_0,q_1,q_2,q_3)=(j,k,h,i).
\]
The verifier clears the Vandermonde denominator and the denominator of the four weights by arbitrary-precision arithmetic. There are 8855 choices of the divisors and 66836354 increasing input quadruples. Of these, 573 produce a positive integer \(T^2\), and 161 of those are perfect squares. None give a common multiple in \(10^6j<T\le24,000,000\) divisible by all four complementary divisors. The positive-control interpolation recovers \(T=139230\) from the actual four inputs \(1,8,12,25\) on \((1,2,53)\).

A separate computation checks the first previously undecided interval \(4,000,000<T\le5,000,000\) without cubic interpolation. Here the four denominators must be exactly \(4,3,2,1\). In particular \(T=12t\). For every \(333334\le t\le416666\) it enumerates all ordered strict factorizations \(1<A<B<C\) with \(ABC=(3t)^2\). Every primitive chart attaining this ordinate has first input \(x=\gcd(A-1,B-1,C-1)\), which recovers all three coefficients. Of 113909905 such factorizations, 33184 can have integer abscissas in all three real intervals. Testing just the first required ordinate \(4t\) excludes every one.

Run `node verify-four-large-ordinates.mjs` from this directory to replay the complete interpolation, the direct factor sweep and the positive control.
