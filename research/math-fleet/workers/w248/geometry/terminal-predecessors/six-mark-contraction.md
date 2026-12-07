# Six literal generators separate the two sides of a regular even collar

The polynomial-tail theorem and strict uniform contraction have a particularly short marked proof. No matrix-axis test or systolic lifting of a bounded marked path is required for the step separating its three predecessor channels. The actual cut-off bounds improve to the following explicit values: for every even n≥2^(10^9) and V_j≤n^(10^−6),

    g_(j+1) ≤ (1−10^−7)g_j.

The definitions of the native face collar, Q and its counted defects are in explicit-even-contraction.md. This note reduces the radius for which its collar must be regular.

## The characteristic two-face computation

Use a string of regular faces with its consistent edge orientation, and write x_i for the high site on the i-th shared side and m_i=x_i s for that side's middle. Let e be the sign of the direct translation from x_i into the next shared side. Then x_(i+1)=x_i t^e s, m_(i+1)=x_i t^e. In the regular face containing these two shared sides, the unshared middle, shallow partner, and external leaf are respectively

    u_i=x_(i+1)t^e,    ℓ_i=u_i s,    v_i=u_i t^e.

Indeed the hexagon starting at x_i traverses t^e,s,t^e,s,t^e,s successively. The vertex x_(i+1) is high, so its unshared translation neighbor is the middle of that pair. The other translation from u_i reaches its exterior shallow leaf. The same formula for the preceding face puts the right escape x_i t^(−e) at u_(i−1). The incoming sign at x_i is −e because the two faces use different translation edges at that point.

For g=±1 test the *literal word*

    t^g s t^(−g) s t^g s.

Starting from any high site with its three succeeding oriented faces regular, there is a sign g for which all six steps remain at the high and middle ranks j+2 and j+1. Therefore left translation of that entire marked path by ANY one generator leaves all six vertices, and the start, in the induced right upper set U_j.

In contrast, at the right escape u_(i−1) both right marked words exit U_j. For g=−e the first step is its exterior leaf v_(i−1), whose only neighbor inside U_j is its translation back to u_(i−1). For g=e the first four steps go to x_i, m_i, ℓ_i, u_i in that order; the next step goes to the leaf v_i and its rotation leaves U_j. In particular this test records actual intermediate vertices, not just the final product.

Use the three images xs, xt^(−e), and t^f x, with f the outgoing phase of x⁻¹. The first is injective. A right escape has exactly one high translation neighbor (the other is its shallow leaf), hence determines its source, including its phase. Similarly each left escape determines its source. The right rotation neighbor of xs is high and that of any right escape is shallow, separating those two channels. A left escape passes a right six-letter test by left-translating its source's genuine high chain, so it cannot coincide with a right escape. Finally, after inversion an xs image is a single left translate of a regular high and therefore passes a right test, whereas the inverse of the left escape is a genuine right escape and fails both tests. This separates all three channels.

## Quantitative consequences

Use the estimates of explicit-even-contraction.md through the construction of the directed chain graph. It has at most 246Q vertices without exactly one incoming and one outgoing edge, and at most 9Q high sites lie outside its normal shared vertices. Each intact chain has undirected degree at most two. Removing the radius-three neighborhoods of those defective vertices excludes at most 7·246Q additional normal shared sites. At every remaining site the immediately preceding face and its three succeeding faces exist, have the correct orientation and are regular with certified exterior leaves. Regular cyclic chains may also be used since the literal word computation uses no distinctness assertion about its consecutive heights. Removing sites which fail the corresponding left criterion now costs at most 2(9+7·246)Q=3462Q in total.

Thus h_(j+1)+z≥3(t−3462Q). The direct estimates h_(j+1)≤2t+45Q and z≤6Q give t≤10437Q. Since U≤5t+97Q, we obtain **U≤60000Q** for the original projective collar, without invoking the signed sector recurrence. The network of marked paths is entirely intrinsic to U_j.

For n≥2^(10^9), σ≥0.99 log₂ n and L≥σ/5. Therefore when U≤V_j≤n^(10^−6) one has

    (Στ)/U ≤ 4/σ + log₂(2U)/L < 5.1·10^−6.

For U>10^6, the bound U≤60000Q gives h_j−h_(j+1)≥(1/60000−5.1·10^−6)U−1. The signed drop is at least twice this minus eight, exceeding 10^−7(2U+4). When U≤10^6 the dual girth implies τ=0 in every component, and the bounded-tail argument in explicit-even-contraction.md gives a strict integer drop. As g_j≤2·10^6+4 it also exceeds 10^−7g_j. This includes the empty and singleton projective tails and proves the claim.
