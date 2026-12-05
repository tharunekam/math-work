# Symmetric pairs: an all-height obstruction for every A up to 10,000

For every integer 1≤A≤10,000 and every integer B>A, the positive integer (1+A²)(1+AB)(1+B²) is not a square. This excludes new positive simple-pole sections whose corresponding symmetric pair lies in this range, by LaurentUnits.md. There is no cutoff on B.

Let E be the squarefree kernel of 1+B². Every prime dividing E divides (1+A²)(1+AB). If a prime divides both 1+B² and 1+AB, reduction gives A²≡−1 modulo that prime. Thus E divides the radical of D=1+A². The case E=1 is impossible because B²+1 lies between consecutive squares. For every remaining squarefree divisor E>1 put K=sf(DE). A solution would satisfy

    B²−E z²=−1,            K(1+AB)=square.

The continued fraction of √E has a negative-norm unit precisely when its period is odd. If h is the smallest positive abscissa of such a solution, all positive abscissae are exactly B₀=h, B₁=4h³+3h, and Bₙ₊₁=(4h²+2)Bₙ−Bₙ₋₁. These are the real parts of the odd positive powers of the fundamental negative unit in Z[√E]. One may start with B₋₁=−h. The implementation computes h by the integral continued-fraction recurrence, and counts the full period even when it finds no negative solution.

For each modulus m the pair (Bₙ₋₁,Bₙ) visits a purely periodic orbit, since its recurrence is invertible. Enumerate one full period p, retaining residues j for which K(1+ABⱼ) is a square modulo m. For a working index modulus M, project these allowed residues modulo gcd(M,p) and intersect their full inverse image in Z/MZ with the surviving indices. An empty set precludes every nonnegative n. Trying a larger M only refines the necessary-condition test. All arithmetic used in the modular loop is integral. The code prints every fiber it leaves unresolved.

The exact run used GMP and C++17:

    g++ -O3 -std=c++17 symmetric_period.cpp -lgmpxx -lgmp -o symmetric_period
    ./symmetric_period 1 10000 499

It considered 79,766 squarefree divisors. For 12,216 the negative Pell equation had no solution. The period intersections eliminated 67,549 more. The only survivor was A=1,E=2,K=1. A second run using blocks of 500 produced the same exceptional list. For illustration, in the earlier quartic calculation the fiber A=55,E=3026,K=1 required several binary quartic equations. Here moduli 16,9,27,49 and M=2520 suffice. A=51,E=2602,K=1 is excluded by 16,25,49,121.

## The exceptional fiber A=1

Any symmetric pair with A=1 supplies an integer y satisfying y²=2(1+B)(1+B²), hence a point (X,Y)=(2(B+1),2y) on the elliptic curve

    Y²=X(X²−4X+8).

The elementary 2-isogeny descent for y²=x(x²+ax+b) maps a point with nonzero x to its x squareclass, maps the point (0,0) to the class of b, and maps infinity to the trivial class. Possible squareclasses are the signed squarefree divisors of b. On the displayed curve x is nonnegative because x²−4x+8 is positive for all real x, so the image is exactly {1,2}. Its 2-isogenous curve has coefficients (8,−16), whose image contains 1 and −1. For a class d=±2 on that curve the standard quartic is

    w² = d u⁴+8u²v²−(16/d)v⁴

with coprime u,v. Odd u would give w²≡±2 modulo 8. Even u forces odd v and w²≡8 modulo 16. This excludes both remaining squareclasses. The product of the two descent-image sizes is 2^(rank+2), proving rank zero. Counting at the two good primes gives #E(F₃)=2 and #E(F₅)=4. Together these force rational torsion of order two, already accounted for by infinity and (0,0). Neither has X=2(B+1)>0.

## Independent checks and degree-one scan

A certified Gaussian-integer factorization and quartic-Thue check at A≤128 was run independently. All timeout fibers in that calculation were then resolved by explicit recurrence periods. The first 10,000 result above needs only the standalone recurrence program and the exceptional elementary argument. Before applying periods, scanning the negative-Pell lists through B≤10^1000 for A≤5000 and B≤10^200 for 5001≤A≤100000 gave no pair among respectively 8,703,148 and 32,010,663 admissible positive abscissae. These bounded scans are now superseded on the ranges covered by the all-height argument.

For the complementary positive search, the segmented squarefree sieve two_mark_neighborhoods.cpp enumerated the 23,534 nondegenerate u<v pairs with 1≤a<b≤640, u,v≤65,536 and both prescribed squareclasses trivial. Its 72,487 single-mark incidences gave 23,557 pairs before dropping square uv. Exact pole-order-one reconstruction retained only the regular input in all 23,534 cases. Among them 19 field-matching neighborhoods have abuv square and ab nonsquare. Direct tests of the three branched numerator patterns to pole order eleven and of the unbranched Laurent pencil found no additional section on any of these 19 cases. The general LaurentUnits.md explains the outcome at pole order one.
