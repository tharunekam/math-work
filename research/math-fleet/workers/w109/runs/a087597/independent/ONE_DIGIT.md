# An unbounded triangular family with exactly one interior digit in error

For each positive integer r, there are explicit triangular numbers m and y of unbounded size for which the ordinary decimal words D(m) and y have length 2r+2 and disagree in exactly one digit. The differing digit is interior, with r+1 equal digits to its left and r equal digits to its right.

Put Y = 10^r, X = Y², n = (40X−1)/3 and j = 6Y. Since X ≡ 1 (mod 3), n is a positive integer. The values m = T(n) and y = T(j) obey

    9m = 800X² + 20X − 1
    D(m) = 18X
    y = 18X + 3Y.

For the first equality multiply n by n+1 and divide by two. Let k=2r. The decimal word for m consists of k eights, one nine and k+1 ones. Its value, multiplied by nine, is

    8(X−1)·100X + 9·9·10X + (10X−1) = 800X² + 20X − 1.

Every repeated digit contributes a zero to the difference word. The transitions 8→9 and 9→1 give 1 and 8, followed by k zeros. Omitting leading zeros leaves 18X. Adding 3Y to 18X changes only the digit at position r from the right, counted from position zero. It changes a zero to a three with no carry. The two triangular input indices and their comparison values grow without bound. In fact 8D(m)+1=(12Y)²+1 lies strictly between consecutive squares, so these inputs do not themselves solve the original conjecture.

| r | n | m | D(m) | j | y |
|---:|---:|---:|---:|---:|---:|
| 1 | 1333 | 889111 | 1800 | 60 | 1830 |
| 2 | 133333 | 8888911111 | 180000 | 600 | 180300 |

The fraction of matching digit positions is (2r+1)/(2r+2), tending to one. The output words in this family are sparse. The result concerns Hamming distance in the ordinary decimal representation and gives no terms of the exact equality D(T(n)) = T(j).

## The exact correction

An input whose image equals T(6Y) must, in most-significant-digit-first order, have a run of p≥1 copies of A, a single digit B, r copies of C, and r+1 copies of E, where |A−B|=1, |B−C|=8, |C−E|=3 and A>0. The leading repeated digits are exactly the leading zeros discarded by the difference map. Among the five digit choices, (A,B,C,E)=(7,8,0,3),(9,8,0,3),(8,9,1,4) are impossible for triangular inputs already for r≥1. A trailing string of at least two threes gives m≡33 (mod 100), hence 8m+1≡15 (mod 25). A trailing four gives 8m+1≡3 (mod 5). Neither residue can be a square. The remaining run choices are (1,0,8,5) and (2,1,9,6). The construction above does not decide whether either can be triangular for unbounded r.

Run `python one_digit.py` for an exact arithmetic and digit-orientation check on r=1,…,300 and enumeration of the five run choices.
