# Strict loss after first collision and a quantitative signed boundary term

The optimal adjacent inequality at e2fd9c27c0116ddcdb376c1cb6a9da0801033fc2 is strict at every positive signed input sphere after a loss from the integral model. More precisely, put k=d−1≥3, H=2F_(k+2), r=F_(k+3)/F_(k+2), q=φ⁻¹ and c=q⁸/32. Then

    g_(k+1) ≤ r g_k − [c/(k+3)] (g_k−4)_+ (1−g_k/(2H)).

If 0<g_k<2H, then g_(k+1)<r g_k, also when g_k≤4. Thus equality at a nonempty input of the optimal ratio occurs precisely when the two consecutive signed layers both have their full integral sizes. Once the retained fraction drops below one it declines **strictly at every remaining positive input**, including the final step to zero. This uses the actual signed cardinalities at all levels.

## Every edge pays both endpoints

The allocation of golden-debruijn.md can assign each endpoint at least 1/64 of every edge. For k≥5, f(v)/h(last) is between 3/40−7(5/8)^11 and its complement. The lower endpoint is greater than 1/32. Since the extra factor q h(appended) lies between q>1/2 and 1, the source share exceeds 1/64 and the destination share exceeds 1/32. For k≤4 the explicit interior version of the four rational certificates is checked directly. This bound lifts to the two-sheet projective language word-for-word. The six-element signed group at n=2 is handled by its explicit four ranks; the projective allocation below is for the integral projective word graph and its finite quotient languages.

Give the latter integral projective graph the transition P from the binary graph. Its stationary mass is proportional to h(first)h(last). For an arbitrary set A of vertices, every edge directed from A to its complement contributes at least 1/64 toward the unused capacity of A. This is additional to the unit for each omitted edge having both endpoints in A. We quantify how many outgoing crossing edges there must be.

## Paths between every pair of genuine signed-translation projective words

At k≥2 each integral canonical word can be read as a k-term walk of states p,m,sp,sm. These respectively mean positive translation, negative translation, rotation following a positive translation, rotation following a negative translation. An initial rotation is determined by the sign of the following translation. The allowed transitions are p→p, p→sp, sp→m, m→m, m→sm, sm→p. From any state to any state there is a walk of exactly four steps: follow the directed four-cycle and pad using a loop at p or m, or use the complete four-cycle when the start and end are the same nonlooped state. Consequently any k-word v reaches any k-word w in exactly k+3 steps. Go from the last state of v to the first of w in four steps and append the remaining k−1 states of w. The probability of this particular walk is q^(k+3) h(last of w)/h(last of v)≥q^(k+4).

There are H=2F_(k+2) projective words. Normalized stationary masses are between 1/(φ²H) and φ²/H. Write B_out for the number of directed edges leaving A. In stationarity the probability of starting in A and being outside it k+3 steps later is at least |A||Aᶜ|q^(k+4)/(φ²H). A crossing must occur at one of these steps, so the same probability is at most (k+3)B_out φ²/H. Since H q^k≥2,

    B_out ≥ [2q⁸/(k+3)] |A|(1−|A|/H).

Every proper nonempty A also has at least one outgoing edge by the explicit connectivity. This remains useful even when the displayed numerical bound is below one.

## Use of the boundary in the original signed comparison

Take A as the h_k finite projective canonical words. If J missing words with both endpoints in A are used in the signed-spike proof, the sharpened capacity inequality is

    h_(k+1) + J + B_out/64 ≤ r h_k.

The same missing words and corrections as in signed-sharp-ratio.md still pay the entire signed central adjustment. Therefore g_(k+1)≤r g_k−B_out/32. For k≥3 the signed correction c_k=g_k−2h_k is between zero and four. Thus h_k≥(g_k−4)_+/2 and 1−h_k/H≥1−g_k/(2H), proving the stated quantitative signed bound.

If 0<g_k<2H then h_k<H. Whenever h_k>0, connectivity makes the signed inequality strict. If h_k=0, there are no later projective spheres. A positive signed output can only come from the listed correction spikes. The cases at B+1, at A+2 with A<B, and at m or m+1 in the even exceptional case all require explicit present projective parents at k. The only possible remaining positive output is a final spike already bounded by its preceding signed correction, hence strictly smaller than r g_k since r>1 and g_k>0. A zero output is also strict. If instead g_k=2H, equality is equivalent to g_(k+1)=2rH by arithmetic. The nonempty equality characterization follows.

For example, whenever g_k≥8 and its retained fraction u_k=g_k/(2H) is ≤1−ε, the result gives u_(k+1) ≤u_k(1−c ε/[2r(k+3)]). Iterating while those conditions hold gives explicit multiplicative loss along a whole run of layers. The normalized loss concerns an upper bound on each growth ratio and does not itself determine the sign of g_(k+1)−g_k.
