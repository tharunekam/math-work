# Exact classification in the three rational leading-digit cases

For n≥1 write m=T(n)=n(n+1)/2, let b be its leading digit and L its decimal length, and put C=8b·10^(L mod 2). Among all n for which C is a square, D(m)≤n, and D(m) is triangular, the complete list of indices is **6, 7, 33, 66**. Here D concatenates absolute differences of consecutive decimal digits. The associated triples (m, output index, D(m)) are (21,1,1), (28,3,6), (561,5,15), and (2211,4,10). This is an all-index theorem; no limit on the decimal length is assumed.

## Reducing to six explicit sequences

Write q=10^floor(L/2), p=3(2n+1). By the signed decimal telescoping identity in SMALL_VALUES.md,

    |p²−Cq²| ≤ 80D(m)+63 ≤ 80n+63.

The square cases are exactly (b,L parity,s=sqrt(C))=(2,even,4), (8,even,8), (5,odd,20). Set t=p−sq. Since p+sq≥6n+3, initially |t|≤16 for n≥1. Then p+sq=2p−t≥12n−10. For n≥34 the inequality 80n+63<7(12n−10) implies |t|<7. Furthermore t is odd and is congruent to −s modulo 3. These two restrictions leave precisely the six rows below. We have n=(sq+t−3)/6 and m=((sq+t)²−9)/72.

In the table, a bracketed digit with a superscript denotes that many repetitions, and adjoining words are concatenated. The table applies for k=floor(L/2)≥3, where q=10^k.

| s | t | Digits of m | D(m) |
|---:|---:|---|---:|
| 4 | −1 | [2]^k [1]^k | 10^(k−1) |
| 4 | 5 | [2]^k [7]^(k−1) 8 | 5·10^(k−1)+1 |
| 8 | 1 | [8]^(k−1) 9 [1]^k | 18·10^(k−1) |
| 8 | −5 | [8]^(k−1) [7]^k 8 | 10·10^(k−1)+1 |
| 20 | 1 | [5]^k 6 [1]^k | 15·10^(k−1) |
| 20 | −5 | [5]^k 2 [7]^(k−1) 8 | 35·10^(k−1)+1 |

Each word identity follows by evaluating a run of digit a and length h as a(10^h−1)/9, multiplying it by 10 to the number of following positions, and summing. Equivalently the six word values after multiplication by 72 are, in row order,
16q²−8q−8, 16q²+40q+16, 64q²+16q−8, 64q²−80q+16, 400q²+40q−8, and 400q²−200q+16. These are exactly (sq+t)²−9. Reading off the nonzero boundaries gives the last column.

## Eliminating every large exponent

Let r=k−1. In all six rows the output has the form A·10^r+c, with 1≤A≤35 and c∈{0,1}. If it equals T(j), put y=2j+1 and z=1 for c=0 or z=3 for c=1. Then

    (y−z)(y+z)=8A·10^r.

The factors are positive and differ by 2z, which is prime to 5. One of them therefore contains the entire factor 5^r, so 5^r≤y+z. On the other hand y+z≤sqrt(280·10^r+9)+3≤18·sqrt(10^r) for r≥1. For r≥7 this is impossible because (5/2)^7>18². Thus k≥8 yields no solution on any row.

For k=3,…,7 the thirty square tests in rational_centers.js give no solution. For k≤2 the input has at most five digits, so n≤447 suffices to cover all inputs as well as the n<34 range used above. The same script performs direct integer tests throughout this range and returns exactly the four displayed witnesses. Run it with `node rational_centers.js`. The proof uses elementary integer and decimal arithmetic.

In particular, any further small-output triangular pair has an irrational sqrt(C) and must lie in one of the remaining leading-digit cases. The unrestricted OEIS infinitude question also includes all outputs exceeding n.
