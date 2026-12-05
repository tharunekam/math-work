# The only adjacent signed jumps faster than φ occur in the exact integral prefix

Let g_d be the original signed sphere size, s_d the corresponding integral size and Δ_d=s_d−g_d. At every modulus and every d≥4 with a nonempty previous sphere,

    g_d>φ g_(d−1)  if and only if  d is odd and both spheres have their full integral sizes.

In fact, as soon as either of the two ranks has a loss from the integral group, one has both strict inequalities

    g_d < φ g_(d−1),          Δ_d > φ Δ_(d−1).

This includes the transition to the first empty sphere. Thus after the first collision, the retained count scaled by φ^d falls strictly and the collision deficit scaled by the same exponential grows strictly through the whole remaining signed support. This is stronger than monotonicity normalized by the alternating Fibonacci ratio.

Write a=g_(d−1), b=g_d, U=F_(d+1), V=F_(d+2), r=V/U, M=Va−Ub. The sharp ratio and its boundary refinement show M≥0. If the projective previous sphere is nonempty and proper in its integral model, the lifted word graph is connected and an outgoing boundary edge contributes at least 1/32 after doubling. The same argument applies if either correction spike is being paid. Hence M≥U/32 in this case. For d≥10, U≥89, so M≥2.

For m≥2 one has 4q^m F_m<2, with q=1/φ. Indeed at m=2,3 the assertion follows directly, and the sequence q^m F_m thereafter forms the convex combination with weights q and q² of its preceding two values. Using V−φU=(−q)^(d+1) gives

    U(b−φa)=(−q)^(d+1) a−M,
    U(Δ_d−φΔ_(d−1))=(−q)^(d+1) Δ_(d−1)+M.

Since 0≤a,Δ_(d−1)≤4U, their two oscillatory terms have absolute value strictly less than two. Thus M≥2 proves both signs simultaneously. If the previous signed sphere is deficient and positive, its projective sphere is proper. In the case that this projective sphere is empty, the signed-spike analysis gives b≤a: every earlier kind of positive spike needs an actual projective parent, and a last spike is covered by its predecessor. Hence M≥V−U≥2 at these d as well. If the input is full but the output is deficient, one has Δ_(d−1)=0 and Δ_d≥1; also b−φa≤4(−q)^(d+1)−1<0.

It remains to justify d=4,…,9. For n>34 the true integral entry envelope H₉=17 at 3d621a5a74ce1c7f7a6c2a85eb5fc3858d9ec3fe already makes the radius-nine ball inject. For n≤34 the accompanying finite integer replay checks the two conclusions directly whenever the previous sphere is nonempty. It includes the first empty output when relevant. Comparing nonnegative b with φa is exactly the integer test b² against a b+a². If both signed layers are full, their ratio is V/U, whose sign relative to φ is determined by the parity of d+1. This also rules out equality with φ when a>0. The replay verifies the threshold classification independently at all 1023 original moduli through 1024; within the tested nonempty-input range there are 8,705 above-φ jumps, all in the integral odd-index case.
