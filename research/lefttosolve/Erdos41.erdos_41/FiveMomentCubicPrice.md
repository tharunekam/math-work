# A five-moment certificate for a cofinal cubic price

For every injection f from the positive ranks into the nonnegative integers with ordinary B₃ image, arbitrarily large ranks j satisfy

    1544247915653983 · j³ < 1000000000000000 · f(j).

The module SecondEllipticCubicPrice uses zero-based indices, writing j+1 for the physical rank. The comparison does not assume monotonicity. The original zero-liminf problem remains open.

For t in [0,1] the physical-shift and angular-disk comparison reduces to (1−m)^(-1/2), m=t²−t⁴. The second-order polynomial P=1+m/2+3m²/8 is a certified lower bound. With n=m+c in homogeneous coordinates, the exact difference 64n⁵−c(8n²+4mn+3m²)² equals 40c²m³+95cm⁴+64m⁵. The actual radial coordinates and safe physical shifts then compare the geometric signal against tP(t).

Writing a=B², b=A², let t=(a/b)^d at offset d and let X=b^(9M). The integer weight 8XtP(t) decomposes exactly, with E_k(d)=a^(kd)b^(9M−kd), as

    8 E_1(d) + 4 E_3(d) − E_5(d) − 6 E_7(d) + 3 E_9(d).

For k between one and nine the growth factor relates b^k E_k(d+1) to a^k E_k(d). Thus each of the five finite sums telescopes. If z a^(M+1)≤b^(M+1), then

    (1−1/z) b^k/(b^k−a^k) ≤ Σ_d E_k(d)/X ≤ b^k/(b^k−a^k).

There is one orientation at d=0 and two at every positive d. The missing orientation costs exactly 8X. With A=2³², B=A−1, J=2⁷⁶, M=30A, z=4³⁰, and integer disk radius 2³⁵, lower bounds for k=1,3,9 are 2147483648, 715827883, 238609294. Upper bounds for k=5,7 are 429496731, 306783379. These five integers give the total oriented angular lower numerator 36977623178 against denominator eight. Every finite physical-shift loss, integer angular rounding, terminal offset, and energy cost remains in the comparison. The squared signal-to-cost ratio falls strictly between 1.544247915653983 and 1.544247915653984. The limiting second-order constant is 4(113/105)²/3=51076/33075.

The independent integer program verify_second_angular.mjs recomputes every scalar, checks both neighboring 15-decimal bounds, and replays the homogeneous inequalities on 560 sample angles. The geometric telescopes use integer exponents symbolically; they do not materialize the physical grid with 128,849,018,880 positive offset indices.
