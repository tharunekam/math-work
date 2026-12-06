# Trace and conjugacy bounds for the actual adjacent marked spheres

Let G=SL₂(ℤ/n), with the original four marks S,S⁻¹,T,T⁻¹. Write H(X) for X together with all its left and right marked neighbors and Y=H(X)∖X. The following inequalities hold for every subset X. In particular they give original adjacent-layer bounds from a single ball or a single upper tail.

For g=[[a,b],[c,d]], put t=a+d and y=b−c=tr(gS). Use the two integer counts M(t,c) and P(t,y) for matrices in X with the indicated coordinates. Let L(c)=n/gcd(n,c), and put

    J_c(m) = m + 1[L(c) does not divide m].

Let F(t,y) record whether a matrix in G with these two coordinates commutes with S. This is a purely arithmetic test. The matrix must have a=d, b=−c, determinant a²+c²=1, t=2a and y=−2c. Put

    K_{t,y}(m) = m + 1[m odd and F(t,y) false].

Define the two exterior demands

    e(t,c) = max(0, J_c(M(t−c,c))−M(t,c), J_c(M(t+c,c))−M(t,c)),
    f(t,y) = max(0, K_{−y,t}(P(−y,t))−P(t,y), K_{y,−t}(P(y,−t))−P(t,y)).

Then

    |Y| ≥ Σ_t max(Σ_c e(t,c), Σ_y f(t,y)).

**Proof.** Left and right multiplication by T both send the (t,c) cell to the (t+c,c) cell. Their images of a subset A have equal size. If their union has size |A|, the two images coincide and A is invariant under conjugation by T. Conjugation retains (t,c) and changes the upper-left entry by c, so every conjugation orbit has size divisible by L(c). Thus nondivisibility of |A| forces a strict increase in the union. The same argument applies to T⁻¹. After subtracting the occupied target cell, both incoming bounds hold simultaneously.

For S, both left and right multiplication send (t,y) to (y,−t), and multiplication by S⁻¹ is the reverse quarter-turn. Conjugation by S has order dividing two. If the cell has no commuting matrices, every orbit has size two, so an odd population gives a strict increase. This proves the second cell bound. Summing the two bounds within each common trace t gives the assertion.

For even n, split each source cell by the actual sign homomorphism G→ℤ/2 that sends every mark to one. The formula for this sign is b mod 2 for even c and 1+a+d mod 2 for odd c. Conjugation preserves sign. Apply the same bounds with source counts restricted to a chosen sign and subtracted target counts restricted to the opposite sign. The displayed uncolored estimate remains independently available.

If X is the original B_r, its exterior is exactly the sphere of radius r+1. If X is the original U_r of distances at least r>0, its exterior is contained in the sphere of radius r−1. In either case these tests use neither the points nor the population of the adjacent sphere as input.

**Original census.** The accompanying checker reconstructs the 97 original signed profiles for 3≤n≤99 and compares both estimates at every radius with that actual adjacent sphere. For comparisons before and after the first global maximum, the trace estimates give **1,363 increasing-side and 472 decreasing-side comparisons** out of 2,401 total. Omitting the two conjugacy-orbit corrections, the same trace profiles certify 1,036. The corrections strengthen 3,989 individual ball/tail bounds, by 3,015,314 points in aggregate across levels and radii. They certify 90 terminal comparisons. These are sufficient comparisons; this finite census does not resolve the all-level statement.

The trace estimates strictly improve 286 ball and 265 tail bounds over the independent determinant-capacity estimates. Three increasing-side comparisons newly cross the required threshold.

| n | r | Previous bound | Trace bound | Actual sphere r | Actual sphere r+1 |
|---:|---:|---:|---:|---:|---:|
| 58 | 16 | 8,906 | 9,334 | 9,018 | 13,174 |
| 78 | 17 | 15,190 | 15,384 | 15,334 | 22,432 |
| 94 | 18 | 24,404 | 25,266 | 24,600 | 36,312 |

The exact finite certificate is trace-conjugacy-results.json. Run `node verify-trace-conjugacy.mjs` for all 97 levels, or pass a smaller final level for a quick replay.
