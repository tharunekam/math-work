# Uniform exponents in a powerful fixed point

Write D(u) for the least power of ten greater than u and set

G = 10²⁷ / 402245102011858274169.

The earlier exact positive-contribution product bounds all repeated factors. Isolating a prime power p^a in a fixed point and using D(p)≤10p and D(a)≤10a gives p^a < 100Gpa. For a≥34, the elementary inequality a≤34·2^(a−34) contradicts this bound because

2³³·402245102011858274169 − 100·10²⁷·34 = 55259116234230183485713154048 > 0.

Thus every exponent is at most 33. The conditional arithmetic implication is kernel-checked as `powerful_exponent_at_most_thirty_three`.

## The sharper bounds

Let C_p=10D(p)/p². Removing the selected factor from the contribution product gives an upper bound G/C_p for the other factors. This remains valid when C_p≤1 because G/C_p≥G. Consequently

p^(a−2) < G D(a)/10.

The 33 bound makes D(a)≤100. An even fixed point starts with the prime two. The first-block estimate (2D(a)+a+1)/(10D(a))≤3/10 then yields p^(a−2)<3G. The comparison 2²³>3G proves a≤24. An odd fixed point omits the gain C_2=25, so p^(a−2)<(2/5)G with p≥3. The comparison 3¹³>(2/5)G proves a≤14.

The exact final comparisons are kernel-checked as `even_powerful_exponent_at_most_twenty_four` and `odd_powerful_exponent_at_most_fourteen`. The complete linkage to the registered prime-factorization function still requires the general contribution-product argument in Lean. These bounds already justify keeping every powerful exponent below the next decimal-width jump at 100 in the ordinary enumerators.
