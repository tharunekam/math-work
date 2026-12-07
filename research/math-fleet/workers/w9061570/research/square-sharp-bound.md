# Square fixed points are excluded by a finite budget

This argument concerns the actual decimal encoding of an increasing prime factorization. It excludes every nontrivial square fixed point. Its original-function Lean linkage is still pending. The exact rational checks below have an independent BigInt replay and an independent mathematical review from the exact worker.

Write D(t)=10^{digits(t)} for positive t. If the encoded prefix is C and its represented product is F, appending p^a gives
C' = C D(p)D(a) + pD(a)+a and F'=Fp^a.
Because p<D(p) and a<D(a),
(C'+1)/F' <= ((C+1)/F) D(p)D(a)/p^a.

## Initial and intermediate factors

In a square fixed point, every exponent is positive and even. The final decimal digit is therefore even, so the integer is even and its first prime is 2.

For every even a>=2, the initial block obeys
(2D(a)+a+1)/2^a <= 23/4.
At a=2 this is equality. The a=4 case is direct. For a>=6, D(a)<=10*2^(a-6), so the ratio is at most 30/64.

For each intermediate prime p>=3, exponent replacement gives
D(p)D(a)/p^a <= C_p, where C_p=10D(p)/p^2.
Only the primes 2,3,5,7,11,13,17,19,23,29,31 have C_p>1. Their product is
G = 10^27 / 402245102011858274169.
Removing C_2=25 and inserting the exact initial ratio gives the global prefix bound 23G/100.

The elementary width estimate D(a)<=10a and the inequalities
a<=2^(a-6) for a>=10 and a<=10*2^(a-10) for a>=10 give
D(a)<=10q^(a-6) for q>=2 and a>=6,
D(a)<=100q^(a-10) for q>=2 and a>=10.
The exponents 6 through 9 in the first estimate have D(a)=10.

## Largest prime

Let q be the largest prime and a its even exponent. If q=2, the exponents 2 and 4 are direct unequal cases. For a>=6,
2D(a)+a < 3D(a) <= 30*2^(a-6) < 2^a.
Thus q is odd.

If a=2, the encoded integer is 2 modulo 5, which is impossible for a square.
If a=4, the last block is 10q+4 and the preceding part is divisible by 100. The result is 2 modulo 4, whereas an even square is divisible by 4.
Hence a>=6, and the final width contribution is bounded by 10D(q)/q^6.

For q>=37, D(q)<=10q gives the bound
(C+1)/N <= 23G/q^5 <= 23G/37^5 < 1.
The final strict inequality has exact positive margin
37^5 * 402245102011858274169 - 23*10^27
= 4893267057370913654069346733.

## Remaining finite prime budgets

The remaining largest primes are 3,5,7,11,13,17,19,23,29,31.

If 5 does not divide N, omit its factor C_5=4 from the prefix product and exclude q=5. For each remaining q, the exact bound
(23/4) * product_{3<=p<q, p!=5} C_p * 10D(q)/q^6
is strictly below 1. Its largest value is 575/729 at q=3.

If 5 divides N, evenness gives 10|N. Decimal concatenation shows that the final exponent is divisible by 10. It is positive, hence a>=10. For each q>=5 in the finite list, the exact bound
(23/4) * product_{3<=p<q} C_p * 100D(q)/q^10
is strictly below 1. Its largest value is 184/28125 at q=5.

Both cases contradict N=C, which would give (C+1)/N=1+1/N>1.

## Verification scope

The rational arithmetic is reproduced by square_sharp_budget.py and its exact output. The mathematical case analysis was independently reviewed. Existing generic concatenation and exponent-replacement lemmas have pinned native Lean receipts. The complete theorem for OeisA67599.a awaits the original-definition bridge and a clean pinned Lean verification.
