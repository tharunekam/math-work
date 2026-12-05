# An exact exclusion for 3,994,002 cubic index families

Consider P(X)=(aX³+bX+c)/3, with a in {4,10,20}, −999≤b,c≤999, b≠0 and a+b+c divisible by 3. For each individual P in this range, only finitely many k give triangular D(T(P(10^k))). This rules out an infinite-family construction in the entire box, including either sign of the middle coefficient. It does not enumerate every individual finite hit.

These three leading coefficients a/3 are precisely the constant-digit limits found in LEADING_DIGITS.md. The primitive degree-three case is the first in which the next degree can differ from the leading degree by an even positive number while retaining a nonconstant lower term. The middle exponent one passes that necessary parity condition.

## Why one exact exponent suffices for an infinitude test

Write M(X)=T(P(X))=Σq_i X^i. The coefficients are given by

    18M(X)=a²X⁶+2abX⁴+a(2c+3)X³+b²X²+b(2c+3)X+c(c+3).

Their denominators divide 18 and |q_i|≤120000. For X=10^k with k≥12, consider the base-X blocks of M(X). Every such X is 10 modulo 18. For j≥0, the fractional part of the nonnegative-power part S_j(X) of M(X)/X^j is therefore fixed. Its remaining part E_j(X) has absolute value at most 120000/(X−1)<1/18. If E_j is nonzero, its sign is that of its first nonzero coefficient: after removing its initial power of 1/X the remaining tail is again less than 1/18, and the first coefficient has magnitude at least 1/18. Hence floor(M(X)/X^j)=S_j(X)+e_j with e_j a fixed multiple of 1/18 in [−1,0]. The zero high block obeys the same formula. Each base-X digit is thus λX+μ, where λ=−e_(j+1)∈{0,1/18,…,1} and μ=q_j+e_j has magnitude at most 120001.

All such blocks have a stable decimal form throughout k≥12. For λ=m/18 with 0<m<18, write 5m=9s+d, 0≤d≤8. Then

    λX+μ=s·10^(k−1)+d(10^(k−1)−1)/9+(μ+d/9).

The final parenthesis is an integer of magnitude at most 120002. For d≥1 the low seven digits of the baseline are all d, and both their value and distance from 10^7 exceed 120002. Thus the adjustment changes only those last seven digits. For d=0 a negative adjustment borrows once from s, leaving a run of nines; a nonnegative one leaves a run of zeros. The endpoint λ=0 gives a fixed small integer, and λ=1 gives X minus a fixed positive integer. These cases again have a fixed suffix of seven digits and a constant middle run. Removing leading padding from the first nonzero block preserves the fixed boundary words.

Consequently the only nonzero digit differences occur in fixed terminal pieces and at a fixed distance from a block boundary. For every k≥12 their places are powers 10^(ik+d) with i≥0 and fixed integer d. Summing proves that the same rational polynomial H satisfies H(10^k)=D(M(10^k)) **for all k≥12** in this coefficient family, with no further residue refinement. Integrality of the input index holds for every k by a+b+c≡0 mod 3.

By the square-values criterion of ../RIGIDITY.md, infinitely many hits would make 8H(X)+1 a rational polynomial square. It would in particular be square at X=10^12. This implication is what makes the following finite computation an exclusion for all lengths.

## Independent integer checks

The JavaScript implementation used a necessary square-residue test modulo 30030 and checked surviving discriminants by exact integer square roots. Its loop increments the triangular index and updates its triangle. The independent GMP implementation loops in a different order, recomputes each index and triangle directly, and calls mpz_perfect_square_p on every discriminant. Neither calculation found a square. Both included exactly 3,994,002 candidates. The JavaScript preliminary filter retained 299,717.

Run `node screen.js`. For the independent replay, compile `g++ -O3 -std=c++17 -Wall -Wextra -Werror independent.cpp -lgmpxx -lgmp -o independent` and run `./independent`. The candidate pairs, test exponent, bounds and output counts appear in the receipt.

The remaining constructive question includes rational coefficients outside this range, other powers in the index polynomial, and sequences with no polynomial parametrization.
