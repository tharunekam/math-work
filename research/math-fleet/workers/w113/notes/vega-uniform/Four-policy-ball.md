# Four selectors give an L1 radius of 2/25 in the 13-vertex sparse-half problem

For every probability vector w on the registered 13-vertex Vega graph with ∑|wᵢ−1/13| ≤ 2/25 there is a fractional half of unordered edge energy at most 1/50. If the distance is at most 1/13 the stronger conclusion E≤1/52 holds. All these weights have each of the five core pair masses below the 11/50 branch threshold. In fact each pair has weight at most 2/13+1/25 = 63/325 < 11/50.

Use the three endpoint selectors from Three-policy-ball.md and one additional selector taking full capacity at {1,2,6,8,10,11} and filling the remaining mass at vertex 3. On all 169 generator capacities every row is feasible. Write B for the ordered edge form and sᵣ(a) for row r at generator a in units of 1/26. Direct evaluation on all 28,561 ordered generator pairs gives

    maxₐ,ᵦ ∑ᵣ B(sᵣ(a),sᵣ(b)) = 104.

There are two maximizing pairs, transposes of each other. Bilinear convex interpolation as in the three-row proof yields a row with normalized unordered energy at most 104/(4·2·26²)=1/52 everywhere in the inner ball. The independent Python check recomputes the mixed sums from the literal graph rather than bounding the entries by their separate maxima.

To cover the larger ball, write r=‖w−u‖₁ for u uniform. If r>1/13, let v=u+(w−u)/(13r). This is a probability vector at distance 1/13 from u and at distance r−1/13 from w. Take an inner sparse half s under v. Clipping it coordinatewise to the capacities w loses mass δ≤‖w−v‖₁/2. Restore that mass from the unused capacities of w, for example in proportion to their remaining mass. The intermediate half has mass 1/2−δ. Its unordered cross energy with the added mass is at most (1/2−δ)δ. The added mass has unordered internal energy at most δ²/2. Removing mass from the original vector can only decrease energy. Thus the net increase is at most δ/2, hence at most ‖w−v‖₁/4. Equivalently, apply the native `VegaTransport.transfer` and `VegaTransport.deficit_le_half_l1` lemmas to the ordered form and divide by two.

    E ≤ 1/52 + (2/25−1/13)/4 = 1/50.

This argument includes both radius boundaries. It supplies an explicit continuous C00 subcase and does not discharge the remaining arbitrary-weight quantified cell. The Python certificate and complete witness rows are in four_policy_ball.py and four-policy-certificate.json. [Native transport source and receipt](https://github.com/tharunekam/math-work/actions/runs/47520460505)
