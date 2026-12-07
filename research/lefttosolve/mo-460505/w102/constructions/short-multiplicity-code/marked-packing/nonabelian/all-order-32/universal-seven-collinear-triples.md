# At most seven projected collinear triples in any 32-mark equality packing

Assume a weight-twelve pivot in the regular ternary model and nonpivot squared-weight sum 288. Let ell be the number of collinear triples among the 32 distinct projected positive marks in PG(5,3). No group action is assumed.

On the 729 original hyperplanes missing the pivot, write n for the number of their original positive nonpivot marks. Then 8<=n<=18. The factorial moments sum to 729, 7776, 40176 and 133920-27 ell. Every mark contributes 243 and every pair contributes 81. For a projected noncollinear triple the span of the original three rays does not contain the pivot and exactly 27 hyperplanes missing the pivot contain the triple. For a projected collinear triple, the original three rays span rank three by the short-cap property, and their span contains the pivot. Its contribution is zero.

Every integer n in this range satisfies (n-8)(n-13)(n-14)>=0. This polynomial equals 6 binom(n,3)-64 binom(n,2)+364n-1456. Its total is therefore 1296-162 ell, which implies ell<=8. If ell=8, all chart sizes would belong to {8,13,14}. Let A and B be the counts of sizes 13 and 14. Subtracting the all-size-eight first and second moments gives 5A+6B=1944 and 50A+63B=19764. Subtraction yields B=108 and 5A=1296. Integrality excludes this endpoint. Hence ell is at most seven.

In particular the sum of n(n-8)(n-13)/6 over the hyperplanes is 1728-27 ell, always at least 1539. A second inequality bounds the number H of hyperplanes with n>=14. The integer polynomial F(n)=7540-1800n+295 binom(n,2)-25 binom(n,3) has values 0,-140,-185,-160,-90,0,85,140,140,60,-125 at n=8,...,18. Thus F(n)<=140 times the indicator of n>=14, and its total is 3780+675 ell. Consequently H>=ceil(27+135 ell/28).

The ell<=7 bound is sharp for these integer scalar moment equations alone. For ell=7, the distribution N8=361, N12=1, N13=273, N14=83, N15=11, with all other N zero, has exactly those four moments. It is a feasible numerical histogram; an incidence realization of it is a separate question.
