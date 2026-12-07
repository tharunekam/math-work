# Completing the marked physical halves on Vega16 pole cone 296

On the entire closed representative 296, every normalized capacity vector admits a true half of unordered edge energy at most

    1/50 − 512279182843803/6698743652993497825280 ≤ 1/50 − 1/13076354.

The proof uses the physical and harmonic certificates in Pole-296-harmonic-strict.md. It improves the verified mixed coefficients in the 62 cells where the primary slack vanishes on some generator. The limiting facet path is [28,23,18,22]. In this cell the least secondary mixed slack improves from −77/1600 to +1/1600 and the certified secondary interval extends to T=13427/65536.

Take a zero-diagonal generator i and a positive-diagonal generator j. The original secondary policy chooses a doubled physical half zᵢᵏ at i with multiplicities cₖ. If all policy realizations at j use the same doubled half y, their unnormalized mixed cost is linear in y, with site-price vector pᵢ=Σₖ cₖ A zᵢᵏ. A candidate y can therefore be chosen to reduce the largest mixed cost pᵢ·y/Wᵢ over all the zero-diagonal generators.

For each nonempty subset of the zero-diagonal generators, order the sixteen sites by the sum of the normalized prices pᵢ/Wᵢ over this subset. The verifier uses a common integer denominator, and tests each order with the two deterministic vertex orders for ties. At each positive generator j, greedily fill the cheapest sites up to their doubled capacities, stopping at total Wⱼ. Check every coordinate and mass of this half directly. Compare its actual worst normalized cross cost over every zero generator with the original selector policy at j. Retain the best choice found for j. The search need only find one feasible choice.

These choices define a single joint physical policy on a cell. Use the original secondary random label on all zero generators and on each positive generator which retains its original selector. At each other positive generator use its selected deterministic doubled half for all labels. The positive-to-positive part is bounded by the triangle-free inequality for a half of total mass 1/2. Every mixed bound follows from the actual coordinates of the same joint policy. Thus the same three exact Bernstein comparisons and the primary lower bound from Pole-296-harmonic-strict.md apply.

Run `node verify-pole-296-marked-extension.mjs`. The supplementary replay enumerates all 379 cells from the original graph, verifies 189,138 original diagonal evaluations, 212 marked pairs and 54,446 marked-to-positive pairs. Every rational cell gap, mixed minimum and split parameter appears in pole-296-marked-extension-replay.json.
