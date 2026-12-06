# Bilateral excursions at a single prime

Let F(v)=|A∩[1,v³]|/v for a B₃ set A. For q=2 or 3, let U_q(N,δ) and D_q(N,δ) count respectively the upward and downward jumps of size ≥δ of F(qw)−F(w) at 1≤w≤N. Define

B(N,δ)=max(min(U₂,D₂), min(U₃,D₃)).

For every positive integer P there are H≥1 and δ>0, uniformly over A, such that each v≥H with v≤P|A∩[1,v³]| satisfies v≤2H² B(4Hv,δ). Thus one specific prime at that cutoff has many jumps in each direction. The prime may depend on the dense base. If for each positive threshold the lower limit of B(N,δ)/N is zero then the normalized counting liminf in Erdős 41 is zero; if this fraction tends to zero then the full normalized counting sequence tends to zero.

Choose independently one sign at multiplier 2 and one sign at 3. On an exponent n-by-n grid, the sum of the signed increments in each coordinate telescopes separately, so their chosen signed sum is bounded in absolute value by 12n, independent of the signs. If all chosen increments were <δ then the total absolute variation would be ≤4n²δ+12n. Take the corner whose coordinate is n for a chosen positive orientation and 0 for a chosen negative orientation. A monotone grid path from this corner shows any vertex has F at least the corner value minus 2nδ. Hence a dense value at that corner would make every tile corner dense, contradicting the quadratic lower bound on total absolute variation. The scalar estimates and all bounds are uniform in the four possible sign choices.

The corner multiplier Z divides H=2^n3^n. For a dense radius v≥H put u=⌊v/Z⌋+1. For every y∈[u,2u], the corner Zy is in [v,4v] and is dense at parameter 4P. The forced sign occurs at s y for s≤H. The injection y↦(s,sy), with v<Zu≤Hu, proves that the union of the two specified sign sets has at least v/H² elements up to 4Hv.

Apply this four times, choosing the smaller of U_q and D_q separately for each q. The two selected smaller counts sum to at least v/H², so one is at least v/(2H²). This proves the single-prime assertion. The lower-frequency criterion takes cutoffs N with small B(N,δ)/N and tests the radius ⌊N/(4H)⌋. The full convergence criterion tests N=4Hv. No direction is fixed in taking either cutoff: the two minima can change between cutoffs.

As an independent finite check, every one of the 19,683 arrays with entries in {0,1,2} on a 3-by-3 grid was tested at both subgrid sizes and in all four orientations. All 157,464 checks satisfied the signed boundary identity and absolute-energy upper inequality. This finite check corroborates those elementary identities; the general Lean dependency closure awaits its hosted kernel run.
