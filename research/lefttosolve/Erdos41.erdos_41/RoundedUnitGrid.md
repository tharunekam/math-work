# Unit cubics on 133 rounded rank bins

The integer ledger excludes an injective B₃ row satisfying the unit cubic bound on every rank between 2^69 (exclusive) and 2^88 (inclusive).

The decreasing rank endpoints are K, the rank weights are W, and the increasing physical test heights are G. The cap is K(j)^3, the physical endpoint is T(j)=2K(j)^3, and w(j)=K(j)−K(j+1). Each ordered bin pair j,k receives the largest level u satisfying K(j)^3+K(k)^3≤T(u). The exact verifier checks all 17,689 pairs. Their levels are min(j,k), min(j,k)+1, or min(j,k)+2.

Write Q for the sum of w(j)W(j)^4 and M for the largest W(j)^4. The signal S sums w(j)w(k)(W(j)^2+W(k)^2)G(u). The test cost C sums (T(j)−T(j+1))G(j)^2 over j<J and adds (T(J)+H)G(J)^2. The checked general theorem CubicGeometricCertificate.necessary implies (HS)^2≤(8H²Q+16K(0)^3 M H) C for any B₃ row satisfying all these caps. The integer ratio of the left side times one million to the right side, rounded down, is 1,010,256.

Run `node rounded_unit_grid_verify.mjs` in this directory. The data file records every endpoint, weight and signal-row total. Alternating finite quadratic optimizations suggested the input numbers. Every inequality in the verifier uses integer arithmetic after rounding.

The target Erdős problem requires a conclusion for every positive cubic coefficient. This certificate addresses coefficient one. The accompanying Lean modules and their source-matched kernel receipts are tracked separately.
