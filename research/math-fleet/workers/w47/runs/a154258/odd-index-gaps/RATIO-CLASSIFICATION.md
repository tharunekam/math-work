# All multiplicative gaps larger than seven sixths between Fibonacci shifts

Let S be the set of F_s+F_t² with s,t≥2 and at least one of F_s,F_t odd. List its distinct members in increasing order. For consecutive a,b from this list, 6b>7a exactly in the following cases.

* For k≥3, a=F_(2k)−F_(k−1)² and b=F_(2k)+1.
* The five additional pairs are (2,3), (3,4), (4,5), (5,6), and (14,17).

The limsup of b/a along consecutive shifts with a tending to infinity is exactly (5+√5)/6. Between the distinguished even-index gaps the uniform ratio bound is 7/6. This theorem concerns the shifts before adding a prime. It bounds no gaps between the integers represented after adding a prime.

## The two finite chains

For k≥6 write the following interleaving chains, listed in increasing order.

| Even shell | Odd shell |
| --- | --- |
| F_(2k)+1 | F_(2k+1)+1 |
| F_(2k)+F_(k−2)² | F_(2k+1)+F_(k−1)² |
| F_(2k)+F_(k−1)² | F_(2k+1)+F_k² |
| F_(2k−5)+F_(k+1)² | F_(2k)+F_(k+1)² |
| F_(2k−3)+F_(k+1)² | F_(2k+2)+1 |
| F_(2k+1)+1 | |

Every displayed point belongs to S. For the second odd-shell point, use its second expression F_(2k−1)+F_(k+1)², as follows from the odd doubling formula. The first expression fails the parity condition only at k≡1 modulo 3 and the second only at k≡2. For the other displayed sums the two indices cannot both be divisible by three. Since F_n is even exactly at such indices, the parity condition follows. All indices are at least two.

Set x=F_(k−5), y=F_(k−4), so x,y≥1. Each displayed point is an integral quadratic in x and y, using the Fibonacci recurrence and F_(a+b+1)=F_a F_b+F_(a+1)F_(b+1). For each consecutive pair L,U within a chain represent 7L−6U by the four coefficients of x²,xy,y²,1.

| Shell | Coefficient rows in order |
| --- | --- |
| Even | (15,44,31,7), (4,24,29,0), (13,44,34,0), (9,26,21,0), (6,12,5,−6) |
| Odd | (10,38,35,7), (8,14,2,0), (25,92,84,0), (−8,−32,−31,−6) |

All entries of 7L−6U are strictly positive except for the last odd-shell interval, where the value is strictly negative. The separate coefficient rows for U−L are positive at all x,y≥1. The attached program reconstructs and checks those rows, including the constant terms, directly from the recurrence. Thus every pair of actual consecutive shifts inside a nonspecial chain interval satisfies 6b≤7a; an actual consecutive pair cannot have a chain member strictly between it.

The final odd-shell interval has endpoints F_(2k)+F_(k+1)² and F_(2k+2)+1. The first equals F_(2k+2)−F_k². These are consecutive elements of S by the even-index gap theorem, so the displayed large ratio really occurs. For completeness, at even boundary C=F_(2r), r≥4, let L=F_(2r−2)+F_r²=C−F_(r−1)². Squares with t≥r+1 exceed C since F_(r+1)²=C+F_(r−1)². For t=r, the case s≥2r−1 exceeds C since F_(2r−1)+F_r²−C=F_(r−2)²>0, while s≤2r−2 is at most L. For t≤r−1 and s≤2r−1, the difference L−F_(2r−1)−F_(r−1)²=F_(r−1)F_(r−4) is nonnegative. For s≥2r every shift exceeds C. Both endpoints are admissible. The case r=3 appears in the finite list below.

The chains cover every shell starting at F_12+1=145 and continue without a gap between shells. For shifts at most 145 it suffices to test 2≤s≤12, 2≤t≤6 because F_13=233 and F_7²=169. The exact comparison gives nine pairs satisfying the strict inequality. Four are the even-boundary pairs for k=3,4,5,6 and the other five are the stated exceptions.

## Sharp limiting ratio

Write φ=(1+√5)/2. By Binet's formula F_(k−1)²/F_(2k) tends to φ^(−2)/√5. Consequently the ratios of the even-boundary pairs tend to 1/(1−φ^(−2)/√5)=(5+√5)/6. This exceeds 7/6. Every other sufficiently large adjacent ratio is at most 7/6 by the finite chains, proving the claimed limsup and isolating all subsequences that can attain it.

Run `node ratio-classification.js` to reproduce the coefficient and finite-census certificate. Its complete output is ratio-classification.json. Parent even-gap source: W47 fc53d13854e592d430e55a676285494872dae47a, index-obstructions/EvenShiftGap.lean. The combinatorial and algebraic argument above is a mathematical proof. Whole-theorem Lean verification is pending.
