# A four-point B3 row in no cubic Bose–Chowla cloud

The row {0,1,4,14} has 20 distinct unordered triple sums. For every finite field F_q, every cubic extension K, every primitive generator g of K×, every cubic parameter θ, and any integers u,v, its four residues cannot all lie in u log_g(θ+F_q)+v modulo q³−1. This is a finite obstruction that works even without any asymptotic hypothesis.

Because both 0 and 1 are covered, gcd(u,q³−1) divides 1. Thus u is a unit. Invert u, absorb it into a primitive generator x, and absorb the translation into a common nonzero factor. The four powers 1,x,x⁴,x¹⁴ would all belong to one affine F_q-line in K. In particular, R_j(x)=(x^j−1)/(x−1) would belong to F_q for j=4 and j=14.

Put t=x³+x²+x=R₄(x)−1. The primitive element x generates K over F_q, so its cubic relation X³+X²+X−t is its minimal polynomial. In particular 1,x,x² are independent over F_q. Reducing R₁₄ gives

    R₁₄(x) = A(t) + B(t)x + C(t)x²,
    A(t) = 1 − 3t² − 6t³ − 3t⁴,
    B(t) = 1 + 4t + 9t² + 6t³ + t⁴,
    C(t) = 3t² + 3t³.

These integer polynomial identities follow by iterating multiplication by x: the coefficient vector (a,b,c) goes to (ct,a−c,b−c). Membership in F_q forces B(t)=C(t)=0.

Outside characteristic 3, the last equation gives t=0 or t=−1. In either case B(t)=1. In characteristic 3, B(t)=0 gives t⁴=−t−1. Cubing yields t¹²=−t³−1 and hence t¹³=−t⁴−t=1. But the norm of x from its cubic field is t, the negative of the constant coefficient of its monic cubic minimal polynomial. The norm of a primitive element has exact order q−1: its exponent from x is q²+q+1. It follows that q−1 divides 13. The only possibilities for q would be 2 and 14, neither a power of 3. This rules out every characteristic.

The integer B3 property can be checked by the printed 20 sums. It also follows since 4>3·1 and 14>3·4 separate the classes using distinct numbers of copies of the newly added element. The script verify_four_point_cloud_obstruction.mjs computes the three reduced integer polynomials and verifies t¹³−1 modulo the characteristic-three relation. Its exact output is in receipts/four-point-cloud-obstruction.json.

The prefix-transplantation theorem implies that a hypothetical infinite B3 sequence with bounded cubic cost could be replaced by one beginning with this explicit row, at a changed finite constant. Such a sequence would have a prefix incompatible with every single cubic cloud already at depth four. This does not resolve the existence of a bounded-cost integer sequence.
