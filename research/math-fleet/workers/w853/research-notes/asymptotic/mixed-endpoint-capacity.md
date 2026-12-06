# Mixed endpoint capacity for orders 400 through 499

Let D be the natural distance matrix and A the distance-band permutation. Use the notation in convex-cauchy-small.md, with natural and perturbed scales a_i=n h_i and b_i=n u_i. Put q=L/n², T=HAH, V_i=b_i/a_i, d_i=V_i−1 and t=max(1−v₋,v₊−1). This calculation covers all q≥.149 conditional on the natural normalized permanent being below 1.196. The small and medium displacements are separate estimates.

## An individual scale bound

Write r_i for the raw row sums and P_i=Σ_{j≤i}(f(j)−j). The prefix sums are nonnegative, P_0=P_{n−1}=0 and ΣP_i=L/2. The bounds proved by summation by parts and reversible interpolation in convex-cauchy-small.md give Σ|r_i−1|≤Cq, 0≤Σ(r_i−1)≤m²q and Σ|d_i|≤A_v q, where C=m(TV(a)+e) and A_v=(v₊/r₋)[(C+m²)/ω+m²/2]. Here ω is the raw row overlap divided by r₊ and multiplied by v₋/v₊. The argument needs the static ratio and overlap bounds over the indicated displacement interval. It does not require the small-displacement Taylor expansion.

Since n=Σ T_ij(1+d_i)(1+d_j), twice Σd_i equals −Σ(r_i−1)−2Σd_i(r_i−1)−dᵀTd. Using symmetry, ‖T‖≤r₊ and Σd_i²≤tA_vq, we get Σ(d_i)_+≤P₊q with P₊=(A_v+tC+r₊tA_v/2)/2. The natural summand in Td is bounded above at site i by a_i G P₊q/n, with G=max_j a_j max(j,n−1−j)/n<1.45. The remaining term is bounded in absolute value by (a_i m/n)√(2tA_v)q, since a row of A−D has squared sum at most 2L.

For k=min(i,n−1−i), summation by parts in the two shifts of the natural profile gives r_i≤1+[mD' q+2 a_i e√(kq)]/n, where D' bounds n max|Δa|. The end terms are e(P_i+P_{n−1−i}), each P bounded by √(kL) from its shorter endpoint. The interior terms use ΣP=L/2 for each shift. The scaling equation then gives
```
1/b_i ≤ (1+mD' q/n)/a_i + [2e√(kq)+(G P₊+m√(2tA_v))q]/n.
```
Take the better of this bound and b_i≥a_i v₋. The replay checks G and all the position-dependent floors against the finite rational natural scale enclosure used in cutoff-500.md and its 400-series calibration.

## Capacity gain retaining boundary displacements

Let β be a common lower bound on u_i and v_i=u_i−β. Reflection invariance follows by uniqueness of the positive scaling. The finite bilinear rearrangement gives vᵀAv≥(v*)ᵀDv*, with v* centrally concentrated. Also vᵀD1≥(v*)ᵀD1 because the row sums of D increase towards the boundary. The difference between row sums of A and D is P_i+P_{n−1−i}. Expanding uᵀAu against (β1+v*)ᵀD(β1+v*) gives a gain at least β²L+4βΣv_iP_i. Here 1ᵀ(A−D)1=L by summing by parts. As the rearranged vector has the same coordinate product as u, the capacity variational inequality and −log(1−x)≥x give
```
log(cap(A)/cap(D)) ≥ q [2 b_* Σ_i p_i b_i − b_*²],
b_*=nβ,   p_i=2P_i/L.
```
For k≤n/2, the total p-mass at sites of boundary distance <k is at most 2√(2Σ_{j=1}^{k−1}j²/L). This follows by expanding the sum of P_i over both ends as a single signed linear form in disjoint displacement coordinates, and applying Cauchy–Schwarz. If B_k are nondecreasing lower bounds on b_i at distance ≥k (obtained by suffix minima), the expected scale therefore exceeds B_0+Σ_{k≥1}(B_k−B_{k−1})(1−2√(2Σ_{j<k}j²/L))_+. Use b_*=B_0.

Combining the global and raw scaling steps first covers q≥.183. For q in [.155,.190] the bracket is at least 1.2096108. For q in [.149,.155] it is at least 1.2334429. For both intervals the exponential of q times the bracket less q/256 exceeds 1.196 by a positive-term rational Taylor bound. The van der Waerden lower bound on the permuted stochastic permanent then gives the targeted log-permanent gap ≥q/256. The overlapping endpoints permit the use of the coarser .190 cap.

Run `node mixed-endpoint-capacity.js natural-profile/profile.json` beside interpolation-shape.js. All comparisons use integers or rational enclosures; the floating-point iteration only proposes the approximate natural scales supplied to the separate residual enclosure. The original full-dimensional Lean statement remains open.
