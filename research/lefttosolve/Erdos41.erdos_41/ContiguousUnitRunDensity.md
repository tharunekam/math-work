# One rank in every hundred thousand in each sufficiently large prefix

For every increasing B₃ sequence of nonnegative integers, every prefix ending at one-based rank N ≥ 64·47²·48·2^120 contains a contiguous run of at least floor(N/100000)+1 indices j with a(j)>j³. In particular the lower natural density of these indices is at least 1/100000.

The rank endpoints are A=2^109 and B=2^120. The 1,100 nonempty rank bins carry integral vertex charges, and 1,117 independent physical cutoffs carry the nondecreasing height sequence. Every physical cutoff is exactly the sum of the two specified integer rank cubes. The charged geometric test permits this many cutoffs by padding the rank partition with sixteen zero-width bins at the bottom. The replay uses the equivalent unpadded rank arrays. A pair is charged at its largest admissible physical level and receives the integer weight floor(sqrt(2(Cᵢ+Cⱼ))).

The ordered-pair signal, primitive energy and repeated-coordinate contribution are as in UniformUnitCubicRuns.md. The exact 1,210,000 ordered pairs give a squared signal divided by the energy upper bound whose parts-per-billion floor is 1065398340. The ratio exceeds (48/47)³ = 110592/103823. This computation uses integers throughout. The complete budgets are embedded in the data and are recomputed by `node uniform_cubic_runs_100000.mjs`.

For each t≥1 use rank dilation s=47³t and physical dilation b=48³·47⁶·t³. The charged mass scales by s, the signal by s² and the norm by b. The strict comparison forces a rank i in (sA,sB] where a(i)>(48i/47)³. Monotonicity puts every integer j in [i,i+floor(i/47)] above its cube.

Let U=47²·48·B and t=floor(N/U). Then t≥64, the end of this good interval is at most tU≤N, and 64N<65tU. Since 65·48·B≤64·100000·A, we have N/100000≤t·47²·A<i/47. This proves the prefix statement, and the lower density follows by division by N.

The finite combinatorial and scaling proof uses the charged rank-bin bound with separate rank caps and physical test cutoffs. The attached native verifier checks both numerical inequalities at this checkpoint. The full data-to-Lean proof and the general zero-liminf Erdős 41 goal remain open here.
