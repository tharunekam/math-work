# Two-parameter search with an arbitrary positive input column

Take a primitive input triple 1≤A<B<C and write x=B/A, y=C/A, with
$$
 v=(1-y^3)/(x^3-y^3),\quad D=v(1-v),\quad b=vx^3.
$$
The two rational points on E'_D are P=(−4D,4D(2v−1)) and Q=(−4Dxy,4D(2b−1)). Every tested S=nP+mQ with n+m≡1 mod 3 has the required weighted row cube classes by the flex descent homomorphism, since P and Q have the same class. A new column would require a nonzero cube (b(S)−v)/(b−v), as well as positive distinct reconstructed roots. Two new such columns with all nine entries distinct would give the full target. The search varies the two independent input ratios jointly.

For all 138,370,165 primitive triples with C≤1000, test all 55 pairs |n|+|m|≤9 satisfying this congruence apart from the original P,Q. These give 7,610,359,075 coefficient tests before modular reduction. Forty primes through 433 reduced them to 1,958. Exact rational elliptic arithmetic and integer cube roots gave 1,228 repeated or degenerate parameters and 730 genuine signed cube ratios. None of the latter gave six distinct positive entries. The 730 indexed occurrences were 728 at (−1,−1), one at (2,2), and one at (−2,0). The filter's complete output (1,958 text lines) has SHA-256 d62462f6df1451e1f256a5964244360e39196e9b95435c35473ccebd88de1c3d. The remaining directions, first-column heights and Mordell–Weil groups are unrestricted by this finite computation. The two independent generators can specialize to dependent points; independence was never assumed for enumeration.

In fact the most frequent signed hit can never produce a positive second column for any 1<x<y. For S=−P−Q the secant through P,Q has S as its third intersection. Substituting the two coordinates in the line equation gives
$$
 \frac{b(S)-v}{b-v}
 =-\frac{x^3+y^3+1-3xy}{(xy-1)^3}.
$$
The numerator factors as (x+y+1)(x²+y²+1−xy−x−y), strictly positive by the sum-of-squared-pairwise-differences identity. The denominator is positive. The row scaling needed to reconstruct the second column therefore has negative cube and a negative real root.

At each sieve prime the code retains everything if A vanishes, the formula for v has zero denominator, D vanishes, or Q and P have equal ordinates. At good reduction it retains every zero numerator. For a point S reducing to infinity, the formal parameter t=−X/Y has t³Y reducing to −1, hence t³(Y−Y(P)) also has residue −1. A cube difference ratio then requires the inverse of Y(Q)−Y(P) to be a cube residue, since −1 is a cube. A rational point exactly at infinity is not a candidate for the original construction. All surviving ratios and all matrix identities are reconstructed over Q. Exact unfiltered enumeration of 22,495 section values on the 409 primitive triples through height 15 confirmed every nondegenerate signed match. The logs include all prime and total counts.

Reproduce in this directory:
~~~
g++ -std=c++20 -O3 -Wall -Wextra -pedantic column_search.cpp -o /tmp/cube-column
/tmp/cube-column 1000 9 40 >/tmp/cube-column-survivors.txt
python column_verify.py /tmp/cube-column-survivors.txt --control 15
sha256sum /tmp/cube-column-survivors.txt
~~~
