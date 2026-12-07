# Two further physical price domains on mask 22526

Two previously open original price domains, (I,U)=(668,1024) and (1248,784), admit an unordered sparse half for every real normalized weighting in their closures. They add three physical cones to the six-orbit certificate d8af95f7fa1c6e8a3c50adf76baf244b9eccc906. The four disjoint complete packets now cover 74 of 81 symmetry representatives and 139 of 150 physical price cones. Seven representatives remain.

The original 369-ray and 831-ray regions are independently reconstructed by the clipping checker. Their 88 accepted pyramids contain 11,476 ray occurrences, 883 positive selector tables and 1,125,156 exact polarizations. Their 1,660 negative mixed coefficients pass one of the permitted exact quadratic tests. Of these pyramids, 21 use 736 successive one-coordinate square completions, with up to 88 for a single pyramid and 1,380 genuinely negative original entries; three use a positive scaling vector. The one-selector 254-ray leaf has all 32,385 pair comparisons nonnegative as written.

## Signed mixed terms

Let B_ij be the homogeneous mixed gap defined in Pulling-price-cones.md. For Schur leaves divide by the positive scale 4 S_i S_j sum(z), giving a matrix G with the same copositivity. Multiply by the integer 10^10 and round each entry down towards negative infinity. The resulting integer matrix is an entrywise lower bound, including at negative entries. Choose a declared pivot k with positive diagonal d and write v_i=min(M_ik,0) on the remaining coordinates. For every vector x≥0, dropping the nonnegative pivot cross terms gives

    xᵀ M x ≥ d (x_k + (sum v_i x_i)/d)^2 + x_restᵀ (M_rest − v vᵀ/d) x_rest.

Round each nonnegative subtraction up to the next integer, obtaining another lower bound on the nonnegative orthant. A pivot having no negative neighbors can be removed whenever its diagonal is nonnegative. The verifier checks every pivot and leaves an entrywise nonnegative final matrix. All operations after decoding the physical endpoints use exact integers. Floating point proposes portfolios and their pivot orders.

## Selection near boundary rays

The search may restrict an individual ray to half selectors whose self cost equals the target whenever it finds no cheaper option in its enumerated candidate set. This is a search choice. Every resulting table still goes through exact box, mass, adjacency, cross-coefficient and full-domain replay. Feasible controls need not follow an analytic selector formula shared by all the rays.

Run `node replay-price-faces.mjs schur` to reconstruct both complete domains and reproduce the registered receipt. `schur-price-game.mjs` exports `scaledPriceCone(adjacency, {sites,vertices}, {tight:true,iters:80,cap:50,restarts:5})`. The previously registered diagonal and palette modules remain available for their original inputs.
