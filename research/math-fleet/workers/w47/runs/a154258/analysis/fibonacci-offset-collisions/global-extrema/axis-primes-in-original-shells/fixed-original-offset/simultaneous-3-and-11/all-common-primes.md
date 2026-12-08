# All common odd-prime candidates for the original inputs m²+3 and m²+11

For odd m and odd prime p occurring at both inputs, set x=m²+3−p. Both x and x+8 are positive odd eligible Fibonacci shifts. The complete list of possibilities for x is contained in four explicit streams and three exceptions:

    F_s+1 (3|s),   5+F_t² or 13+F_t² (3|t),   F_t² (3∤t);
    x∈{27,59,85}.

Consequently a common prime is on one of the four residual lines with constants 2 (ordinary) or −2,−10,3 (squared), or is one of m²−24,m²−56,m²−82.

To prove completeness, take one actual label for each endpoint. Equal ordinary coordinates give the square gap 8, forcing the two squared summands to be 1 and 9. Equal squared coordinates give an ordinary Fibonacci gap 8; the only pairs of distinct positive Fibonacci numbers with this gap are (5,13),(13,21), by checking until the adjacent gaps exceed 8. Parity of x gives the index restrictions in these cases.

When the two squared indices differ and the larger index t is at least 11, F_(t−4)>8. Apply the near-collision lemma in shift-difference/DIFFERENCE-REDUCTION.md to the endpoint with the larger squared coordinate minus the other. Its nonzero difference must be positive and equal to its ordinary summand. The lower endpoint then equals F_t². This argument works in both possible orientations. For t≤10, distinct ordinary coordinates differ by at most F₁₀²+8=3033. The minimum preceding gap at ordinary index k is F_(k−2), giving k≤20. The attached independent enumeration checks the finite 2≤s≤20, 2≤t≤10 rectangle. There are 18 odd pairs with difference 8 and all but the three listed exceptions already lie on the streams. The exception labels in the receipt certify each listed pair really occurs.

This all-index reduction can be used independently of any claim about prime existence or axis witnesses. Every common prime candidate has the displayed form.
