# Exact classification on four affine index lines

Write T(n) = n(n+1)/2 and let D denote the absolute decimal digit differences as in OEIS A040115. Among the 135 witnesses through input index 36 billion, exactly four positive-slope affine lines contain three or more distinct pairs (n,j) satisfying D(T(n)) = T(j). The following table includes **all nonnegative integer solutions on each of these lines**, with no upper bound on the indices. The proof combines finite, reproducible integer calculations with two elementary arguments.

| Input index | All pairs (n,j) |
|---|---|
| n = 4j | (0,0), (4,1), (8,2), (32,8) |
| n = 6j+3 | (3,0), (9,1), (33,5) |
| n = 2j+4 | (6,1), (8,2), (14,5) |
| n = 14j+10 | (10,0), (66,4), (94,6) |

## Decimal lifting

For width k, compare the k lowest digits of T(j) with the differences of the k+1 lowest digits of T(dj+a). Here these k+1 digits are padded on the left by zero if needed. When the input actually has at least k+1 digits, this is a necessary condition for the original unpadded problem. At width zero there are no digit constraints.

The set of surviving j is periodic modulo P(k) = 2·10^(k+1). Indeed T(u+P(k))−T(u) is a multiple of 10^(k+1), and the same holds with d·P(k) in place of P(k). Starting with all residues modulo 20, lift each surviving r to r+hP(k), for h in 0,…,9. Testing only the next digit gives exactly the survivors modulo P(k+1). The comparison uses the absolute difference of the two digits of T(dj+a) beginning at decimal position k and the digit of T(j) at position k, counting from zero at the units.

For every width k, the script separately evaluates the unpadded transform on all surviving residues whose input has exactly k+1 digits. This covers every actual candidate of that length. For the four lines, 0 ≤ j ≤ T(dj+a) < 10^(k+1) < P(k) whenever the input has k+1 digits. Consequently no higher representative needs testing. This treatment of leading digits is essential.

The residue tree becomes empty at width 17 for n=6j+3 and width 194 for n=14j+10. These two finite calculations alone prove the corresponding rows. For n=4j the tree with positive multiples of 10 omitted becomes empty at width 108. For n=2j+4, four residue classes remain at width 10. The following arguments handle both cases for every width.

## The multiples of ten on n = 4j

Suppose j>0 is divisible by 10. Put a=v₂(j), b=v₅(j). Both are positive. The number of trailing decimal zeros of T(4j)=2j(4j+1) is min(a+1,b). For T(j) it is min(a−1,b), since j+1 is coprime to 10. If a positive integer has h≥1 trailing zeros, its image under D has exactly h−1 trailing zeros and the same last nonzero digit. The equality under investigation therefore requires min(a+1,b)−min(a−1,b)=1, which forces a=b.

Write j=10^a u, with u coprime to 10. The last nonzero digit of T(4j) is the units digit of 2u(4j+1), which is even. The last nonzero digit of T(j) is the units digit of 5u(j+1), which is 5. This excludes every positive multiple of 10. The script checks j=0 independently at width zero.

## The persistent classes on n = 2j+4

At width 10 the surviving j in [0,P(10)) are precisely the four satisfying j ≡ −4 (mod 5·10^10). Suppose this description holds at a width k≥10. Write j=−4+5·10^k s; then n=−4+10^(k+1)s. Expanding both triangular numbers gives

- T(n) = 6 − 35s·10^k + 50s²·10^(2k).
- T(j) = 6 − (35s/2)·10^k + (25s²/2)·10^(2k).

The two input digits beginning at position k therefore form the integer (−35s) modulo 100. The required output digit is floor(−35s/2) modulo 10. For the latter calculation, 6/10^k<1/2, so it cannot change the floor of an integer or half-integer. The quadratic terms have the required factors of 100 and 10, respectively. These computations also apply to negative coefficients using the usual nonnegative residues.

The next-digit condition has period 40 in s. Checking residues 0 through 39 leaves exactly 0, 10, 20 and 30. Therefore it holds precisely when 10 divides s. The next survivors are exactly j ≡ −4 (mod 5·10^(k+1)), proving the assertion for every k≥10.

At width k≥10 the least nonnegative representative is 5·10^k−4. Already n=2j+4 ≥ 10^(k+1)−4 implies T(n)≥10^(k+1). Such a candidate cannot have exactly k+1 input digits. All shorter cases are evaluated in the same finite lift.

## Reproduction and scope

Run `python index_lines.py` with Python 3. It prints every width's survivor count and the solutions. The source performs the finite checks using exact integer arithmetic. This is a computer-assisted classification of four affine lines and provides no upper bound for witnesses away from those lines. The full OEIS conjecture remains open.
