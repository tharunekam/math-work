# Period 97 input primality certificate

The remaining 54-digit prime factor of the period-97 repunit now has a reproducible elementary primality proof. The period-97 search covers all 21 denominators of exact order at least 100 and all 86 admissible widths. The relaxed encoding test returns no matches.

Let (n=109399846855370537540339266842070119107662296580348039), (q=605433514307197639660982637751), and take the curve (y^2=x^3+21) modulo (n). The complete recursive Lucas certificate pool proves (q) prime. The point (Q) has affine coordinates

- 77257173901994314681505232284559290852701334558814805
- 20953417943515733691569796585311940741761873355323537

The verifier checks that the coordinates lie on the curve and that (6·21) is coprime to (n). Two implementations check (qQ=O). The first uses affine double-and-add and explicitly inverts only units. The second uses left-to-right projective multiplication and tests every nonzero projective coordinate for invertibility. It took 99 doublings and 57 conditional additions. Increasing the supplied y coordinate by one makes the verifier reject it.

If (n) were composite, let (r) be its least prime divisor. The curve has good reduction modulo (r), and the affine point stays finite. Every operation used in the certificate reduces to the corresponding group operation modulo (r), so the reduction of (Q) has order exactly (q). There are at most two values of y at each of the (r) x coordinates, giving (q ≤ 2r+1). But (r^2 ≤ n), and exact integer arithmetic gives

    (q−1)^2 − 4n = 366549302646976267557129202588154671630006161257761403670344 > 0.

This contradiction proves the 54-digit input prime. The larger curve order and twist calculations used to discover (Q) are unnecessary for checking the certificate. The original fixed-point existence question remains open.
