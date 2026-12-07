# A seven-bit prediction from five sites in four sampled rows

Use the two-track diagonal update from FOUR-RETURN-RIGIDITY.md. Write D(B)_i for one at the eleven contexts in `four_gate_predictor.js`, and zero elsewhere. The context is B_(i−7),…,B_(i−1) in that order.

Suppose first that A initially vanishes. If A is white on the five sites i+1,…,i+5 at all three later times 4,8,12, then B_i=D(B)_i. The whole calculation depends on only seventeen initially free bits B_(i−11),…,B_(i+5). Of the 131,072 inputs, 434 pass the five-site observation at all three times. They have 24 distinct seven-bit predecessor contexts; the predicted bit is zero on 296 inputs and one on 138. Distinct futures cannot change the prediction. Keeping just the first four sites i+1,…,i+4 does not suffice even with the entire B past through i−1: the two seventeen-bit witnesses in the checker have the same eleven past bits, may be continued identically further west, pass all twelve weaker tests, and disagree at i.

Now allow an arbitrary initial first track, including one chosen after seeing all of B. Write M_t for its black population after t ticks on a ring with n sites and E for the number of prediction errors. At each site, a mistake requires either an initially black A in [i−11,i+5] or a black A at one of the five tested sites at time 4,8,12. This holds by finite dependence on the displayed seventeen-site interval. Counting over center sites gives the deterministic bound

`E ≤ 17 M_0 + 5(M_4 + M_8 + M_12).`

For n≥7, fix the first seven bits of B, then traverse the remaining n−7 sites. The sequence of prediction errors determines their bits bijectively, since at each new site there are exactly two possible next bits and exactly one violates the deterministic predictor. Consequently, for integers b≥0, the number of words B admitting even one initial A with 17M₀+5(M₄+M₈+M₁₂)≤b is at most

`2^7 · Σ_(0≤j≤min(b,n−7)) binom(n−7,j).`

Equivalently, under a uniform second row the probability of existence of such a first row is bounded by the lower tail of Binomial(n−7,1/2). For any fixed η>0 the event of weighted cost ≤(1/2−η)n has exponentially vanishing probability. On a two-sided line with independent fair B bits, each prediction has error probability 1/2 exactly, whatever joint law governs A. If that joint law is translation invariant, the resulting densities satisfy

`17 ρ₀ + 5(ρ₄ + ρ₈ + ρ₁₂) ≥ 1/2.`

These statements concern arbitrary spatial profiles and a uniform initial second row where specified. They do not assume that the spatial second track sampled from the actual singleton phases has this distribution.
