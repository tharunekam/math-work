# Counting indices whose digit difference is small

Let T(n)=n(n+1)/2, let D be the unpadded decimal adjacent-difference map, and put
A_θ(N)=#{1≤n≤N : D(T(n))≤n^θ}. Then

| Exponent θ | Count as N tends to infinity |
| --- | --- |
| θ<1 | Eventually constant |
| θ=1 | Θ(log N) |
| 1<θ<2 | Θ_θ(N^(θ−1)) |
| θ≥2 | Exactly floor(N) |

The first conclusion uses Ridout's approximation theorem. All the other estimates are elementary. The counts concern the transform magnitude whether or not it is itself triangular.

## The decimal interval criterion

For integers h≥1 and m with L>h decimal digits, D(m)<10^h if and only if the digits in positions h,h+1,…,L−1 are all equal. For each possible leading digit b∈{1,…,9} they specify the integer interval of length 10^h starting at

    b (10^(L−h)−1) 10^h / 9.

Indeed a transition in position i of D is the absolute difference of digits i and i+1 of m, with position 0 the units. This remains true when D has leading zeros.

For 10^k≤n<10^(k+1), T(n) has one of a bounded number of lengths L=2k+O(1). For 1≤θ<2 take h=floor(θ(k+1))+1, which is smaller than all those lengths once k is large. An index counted by A_θ belongs to the inverse image of one of the intervals above. Distinct T(n) in the bin are separated by at least 10^k, so each interval contains at most 1+10^(h−k) of them. This bounds the count in that bin by O_θ(1+10^((θ−1)k)). Summing the geometric series gives the upper bound for 1<θ<2 and summing constants gives the logarithmic bound at θ=1.

## Matching lower bounds

For 1<θ<2, let k=floor(log10(N/2)), h=floor(θk), and M=5(10^(2k)−1)/9. The last h digits of M are fives. The interval of integers [M,M+floor(10^h/4)] stays within the same high prefix of fives, so D(m)<10^h throughout. For all sufficiently large k this interval lies strictly between T(10^k) and T(2·10^k), since h<2k and M/10^(2k) tends to 5/9. Consecutive triangles there differ by at most 2·10^k+1. The interval therefore contains at least a constant times 10^(h−k) triangular numbers for large k, all with 10^k<n<2·10^k≤N and 10^h≤n^θ. This gives the asserted lower bound for every sufficiently large N.

At θ=1 use n=(10^k−1)/3, k≥2. T(n)=(10^(2k)+10^k−2)/18, whose digits are k−1 fives, then a six, then k−1 ones. Summing these decimal blocks gives the displayed value. Thus D(T(n))=15·10^(k−2)<n. The number of such indices through N grows like log10 N. For θ≥2, D(T(n)) is smaller than any positive multi-digit input T(n) and vanishes on one-digit inputs, while T(n)≤n².

## Finiteness below the transition

Writing b for the leading digit of m=T(n) and L for its length, decimal telescoping gives |9m−b10^L|≤9+10D(m). More precisely 9m−b10^L=−d_0+10Σ_i(d_i−d_(i+1))10^i, where d_i are the digits from the units. Therefore
|9(2n+1)^2−8b10^L|≤63+80D(T(n)).
Put q=10^floor(L/2) and C=8b·10^(L mod 2). The integer 3(2n+1) is odd. When sqrt(C) is integral it is even, so the difference of the squares of 3(2n+1) and q sqrt(C) has magnitude at least a constant times q. When sqrt(C) is irrational, Ridout's theorem for S={2,5} gives, for any ε>0, |sqrt(C)−u/v|≥c_ε v^(−1−ε) at every reduced rational with denominator supported on S. Apply it to 3(2n+1)/q in lowest terms. Its reduced denominator is at most q. Multiplying by q² times the sum of the two positive numbers gives a lower bound of order q^(1−ε) for the difference of squares. There are just eighteen choices of C, and q is comparable to n. Hence D(T(n)) is at least a positive constant times n^(1−ε) for large n. Taking ε<1−θ yields the first row. With the explicit indices above it also gives liminf log D(T(n))/log n = 1. Constants and thresholds from Ridout are ineffective.

If D(T(n))=T(j), then the number of such n≤N with j≤n^β is finite for β<1/2, O(log N) at β=1/2, and O_β(N^(2β−1)) for 1/2<β<1. The implication follows from T(j)≤n^(2β) for nonnegative β and n≥1. For negative β, j is eventually zero and the first row suffices. These are upper bounds on exact solutions. No matching lower bound for exact solutions is asserted.

Reference: D. Ridout, Rational approximations to algebraic numbers, Mathematika 4 (1957), 125–131, https://doi.org/10.1112/S0025579300001182.
