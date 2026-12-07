# Signed deletion ceiling from sixteen points

The signed sixteen-point ceiling of 312 gives Bₙ₊₁=⌊(n+1)Bₙ/(n−2)⌋. The exact normalized ceiling at order 4096 is 785941363/1430607360. For its limiting envelope L, the monotone compensated estimate from RoundedDefect gives

    6442853976229/11727587164160 ≤ L ≤ 25771415937683/46910348656640.

The width is below 7×10⁻¹⁰. The order-256 bracket proves 0.5493<L<0.55. The limiting envelope refers to the recursively propagated signed upper bounds. The maximum realized signed density may be smaller.

For a directed template with k positive-weight colours and arbitrary real probabilities, the same rounding argument as in the signed-deletion-limit note now gives

    W(p) ≤ L − 1/(1400k).

Take M=100k. The coefficient 3L−3/2 exceeds 0.1479, and 2L+1/2 is below 1.6. After coupling the fewer than k residual random positions, the available margin is at least [0.1479M−1.6−6k]/M². Multiplication by 700 reduces the required comparison to 9200k+1120≤10353k, valid for k≥1.

The new kernel source proves the full hereditary recurrence, a separate edge-and-hole deletion step, the numerical bound through order 4096, the order-256 endpoint products and the support-margin comparison. The real limiting and rounding arguments are mathematical derivations. The original Erdős 712 theorem remains open.
