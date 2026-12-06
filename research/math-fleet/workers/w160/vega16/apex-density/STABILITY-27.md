# Stability with coefficient 1/27

Let $A$ be the registered adjacency matrix, $Q(w)=w^TAw$, and $p=u/30$ the unique minimizer in EXACT-MINIMUM.md. Every nonnegative normalized weighting with all independent masses at most $2/5$ satisfies

$$Q(w)\ \ge\ \frac{37}{150}+\frac{1}{27}\|w-p\|_2^2.$$

On the low side, let $J=(I-p\mathbf1^T)^T(I-p\mathbf1^T)$. The 46 weighted orbits in stability-27.json give the coefficientwise identity
$$A=\frac{37}{150}\mathbf1\mathbf1^T+\beta J+
 \frac{1}{D}\sum_{a,b,t,\pi}t\left(h_a^\pi(h_b^\pi)^T+h_b^\pi(h_a^\pi)^T\right),$$
where the sum uses the four permutations in minimum-exact.json. The positive rational coefficient is
$$\beta=\frac{622420765422764106345728925}{16233917800027600922258269129}>1/27.$$
The first 47 forms are the coordinate, independent-set and side forms in the original sharp certificate. Each other form occurs only in a square. All 256 integer cross-multiplied identities are checked against the 41 original edges by check-stability-27.mjs. The quadratic form of every term in the sum is nonnegative on the low side.

On the high side the original certificate gives $Q(w)\ge212450904/800000000$. Since singleton independent sets have mass at most $2/5$, $\|w\|_2^2\le (2/5)\sum_i w_i=2/5$. Also $\|p\|_2^2=86/900$ and $w^Tp\ge0$. The resulting upper bound $\|w-p\|_2^2\le446/900$ satisfies
$$212450904/800000000>37/150+(446/900)/27.$$

## Consequence for the registered paired-half condition

At $p$ split the primitive vector into $X=(2,3,0,0,0,0,3,3,0,0,0,0,0,0,4,0)$ and $u-X$. They have equal mass 15 and ordered energy numerators 18 and 16. For a target weight $w$ satisfying the independence bound, each of its neighborhoods has mass at most $2/5$. Under the simultaneous transport of PAIRED-HALVES.md, the combined cost increases by at most $(4/5)d_{\rm TV}(w,p)$. If this distance is at most $19/360$, one pair has combined cost at most
$$34/900+(4/5)(19/360)=2/25.$$
The existing paired-rounding theorem supplies a registered extreme half with no greater cost.

Finally $d_{\rm TV}(w,p)\le2\|w-p\|_2$ in dimension sixteen. The strict registered complementary-half premise therefore implies
$$Q(w)>\frac{37}{150}+\frac{361}{13{,}996{,}800}.$$

This strengthens the earlier thresholds using the same graph and eligibility conditions. The numerical check verifies the 46-term certificate, the high-side rational comparison, the concrete degree counts and the final comparison. The concrete Lean candidates are SharpDensity.lean for the sharp minimum, attainment, uniqueness and the stability inequality, and RegisteredGap.lean for the displayed registered consequence. The latter uses PairTransportTV.lean, the original CutTransport.lean and PairedRounding.lean, and the original graph definitions. The numerical coefficients and finite proofs have an independent integer replay. Native elaboration of these candidates is pending.
