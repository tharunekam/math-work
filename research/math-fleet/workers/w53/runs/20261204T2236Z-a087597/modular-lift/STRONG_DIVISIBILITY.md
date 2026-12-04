# Simultaneous divisibility by every prescribed modulus

For every M≥1 there are infinitely many distinct positive triangular numbers m=T(n) such that **M divides n, m and D(m) simultaneously**. The leading digit of D(m) is nonzero and its length grows without bound. In particular the same fixed ordinary triangular residue, zero, suffices for every finite set of prime-power tests, even with the triangular input and its index restricted to that residue. This is a statement about divisibility. It does not imply that the positive integer D(m) itself is triangular.

## Digit blocks

For z>0 let F(z) be the integer given by the successive absolute differences of the decimal string 0, digits(z), 0. Put h(z) equal to the contribution of the leading digit to z (e.g. h(338)=300). Suppose the index is n=Σ aᵢ10^{eᵢ} with positive even coefficients. If all linear, diagonal and off-diagonal exponents eᵢ,2eᵢ,eᵢ+eⱼ (i<j) are different and separated by more than the maximum block width, then the digit blocks of T(n) do not touch. The ordinary expansion of n(n+1)/2 has block aᵢ/2 at eᵢ, block aᵢ²/2 at 2eᵢ, and aᵢaⱼ at eᵢ+eⱼ. Taking a padded difference of all these blocks gives 10D(T(n)) after removing the fictitious top transition from zero: subtract 10h(a_t²/2)10^{2e_t}, where e_t is largest. The low padding is real since all eᵢ≥1. This includes the bottom-block trailing difference at position e_min−1. The highest block dominates regardless of coefficient sizes under the width separation.

## A three-coefficient certificate

Write M=2ᵘ5ᵛq, gcd(q,10)=1. Choose two copies of coefficient 4, q−1 copies of coefficient 8, and q copies of coefficient 2. Give the highest exponent to a 2. Let eᵢ=N3^{i−1} in the order just listed, with N≥max(4,u+2,v+2), and 10ᴺ≡1 mod q (no condition for q=1). Uniqueness of base-three digits 0,1,2 makes all used exponents distinct multiples of N. The largest block is 64, of width two. Modulo q, the three copy counts are 2,−1,0, so n≡2·4−8≡0. Hence T(n)≡0 modulo odd q. Counts of unordered pairs may also be evaluated at the negative formal count: binom(−1,2)=1 modulo q since q is odd.

The combined linear, diagonal and same-class pair blocks for coefficient 4 contribute

    2·[F(2)+F(8)]+F(16) = 2·(22+88)+156 = 376.

For coefficient 8 the corresponding total is

    −[F(4)+F(32)]+F(64) = −(44+312)+624 = 268.

The cross-class 4,8 pairs contribute −2F(32)=−624. All classes involving a 2 contribute zero modulo q to the padded count, but the highest block is 2²/2=2, so its missing top contribution is 20. The net coefficient sum is 376+268−624−20=0. Because 10 is invertible modulo q this proves q divides D(T(n)). At 2 and 5, the smallest index exponent is N. Thus n is divisible by 10ᴺ, T(n) by 10ᴺ/2, and all terms of D(T(n)) by 10^{N−1}. Our choice of N proves simultaneous divisibility by M. Taking admissible N arbitrarily large yields unbounded examples. The highest input digit is 2 followed by at least one zero, so D has one fewer digit than the input and starts with 2. For any list of moduli, take M equal to their least common multiple.

The explicit counts in this proof work for every M. Negative numbers appear only as residues of actual nonnegative counts; there is no negative digit, formal input, or assumption about primes in a sequence. The result is compatible with every constructed D being a nonsquare discriminant over the integers. The earlier Math04 common-discriminant family and its local tests do not supply this simultaneous exact-input construction.
