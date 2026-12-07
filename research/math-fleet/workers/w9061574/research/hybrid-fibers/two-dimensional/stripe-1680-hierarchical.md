# Complete moving stripe at vertical period 1680

The 2,540-digit representative `seed` modulo `modulus` in `stripe-1680-hierarchical.json` gives an explicit arithmetic progression of multipliers coprime to 6. For every multiplier in the progression, every nonnegative k and every nonnegative t, the number `1 + m·2^k·3^(1680t)` has a proper divisor. All 607 divisor moduli are strictly greater than one and smaller than the first multiplier.

Run `python3 stripe_1680_hierarchical.py`. The checker uses Python's standard library and its two JSON inputs. It reconstructs the precise CRT integers, checks every logarithm and period used, verifies the 31-factor fixture on all 15,120 coarse cells, and requires every one of the 45 coarse exceptions to be covered in the finite hierarchy. No residual is permitted.

The initial torus uses k modulo 5040 and the three vertical residues 0, 1680, 3360 modulo 5040. A local certificate at anchor (k,l), common step H and period n subdivides into n² children of step Hn. Each chosen character is checked to be invariant under both Hn coordinate shifts. A child without an immediate hit is verified by its own attached certificate. The largest common shift in the checked hierarchy is 8,996,400. The final repair at (2623,3360) uses an independent order-19 layer and sixteen subcertificates.

This proves a full infinite stripe inside the two-dimensional exponent plane of Erdős 203. Its quantifier on the vertical exponent is explicitly restricted to multiples of 1680.
