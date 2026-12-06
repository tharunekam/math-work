# Sharp critical peak envelope for mixed radix moment graphs

Let h≥2 and q=p^e, p>h. In any affine prime-field coordinate system let G be the graph of the first h−1 field powers. Put M=(h−1)e, and interpret its M coordinates as digits with arbitrary radices p≤b_j≤Cp for 0≤j<M. Write B_t=∏_{j<t}b_j, R_t=B_t/p^t. For any parameter subset and low payloads 0≤z<L, encode the high label H as D+LH+z, with L≥c q. Constants below depend only on h,c,C. No carry assumption on the sequence of radices is required for this upper estimate. The vector group containing the high graph already has the B_{h−1} property by Newton's identities (for h=2 it is the one-term identity).

For every X≥L the number of fresh encoded sites in [0,X] obeys

    N(X)/X^(1/h) ≪ (q/L)^(1/h) · max_{0≤t≤M} [p^{−(M−t)/(h−1)} / R_t]^(1/h).     (1)

This holds uniformly over the location of the high-label interval. In particular it applies to any physical interval of length X, and to all X>0 after adding O(X^(−1/h)) to the right. If p≥C^(h−1), the maximum occurs at t=M and the bound becomes

    N(X)/X^(1/h) ≪ (q/L)^(1/h) · R_M^(−1/h).                                        (2)

For all p>h the same estimate holds with R_M^(−α/h), where α=min(1,log(h+1)/((h−1)log C)) for C>1, and α=1 for C=1. In particular with b_j=b=hp and p≥h^(h−1), the exact exponential loss is h^{−(h−1)e/h} up to constants independent of e and p. When the full q points are used and 0≤D≲L B_M, evaluating at the physical endpoint X=D+L B_M proves the matching lower bound in (2). This is a geometric extremal statement about the high graph, whether or not a particular choice of low payloads was used to graft the block into an infinite B_h sequence.

## Proof

Write Y=X/L+2 for the high-label interval length, so Y≥1 and Y≲X/L when X≥L. If 1≤Y<B_M, choose B_t≤Y<B_{t+1} and u=Y/B_t. Split at the next multiple of B_{t+1}, giving at most two pieces with fixed digits above t. Digit t ranges over at most min(p,2+u) consecutive representatives in each piece and the bottom t digits range over F_p^t. Each vector sum of h−1 points therefore has ≤O_h(p^t min(p,u)) possibilities. The B_{h−1} property bounds the piece size by O_h((p^t min(p,u))^{1/(h−1)}). Dividing by (L B_t u)^(1/h), the variable u contributes

    min(p,u)^{1/(h−1)} u^(−1/h) ≤ p^{1/[h(h−1)]}.

At the full next digit its contribution is p^{1/(h−1)}b_t^(−1/h), within a factor C^(1/h) of that maximum. This proves the stepwise envelope L^(−1/h) max_t p^{t/(h−1)} B_t^(−1/h), which is (1) by M=(h−1)e. For Y≥B_M use N≤q directly. For X<L there are at most three high labels, giving the stated rounding term.

The exact integer inequality for the partial digit and the entire tail is kernel-verified in [RadixPeakEnvelope.lean](RadixPeakEnvelope.lean) as `Erdos41.RadixPeakEnvelope.finite_envelope`, with k=h−1. Its assumptions are the partial-digit capacity and the radix bounds.

The ratio between consecutive entries before taking the h-th root in (1) is p^{1/(h−1)}/(b_t/p), giving (2) whenever p≥C^(h−1). In general the negative logarithm of the entry at t is

    (M−t)log(p)/(h−1) + log R_t ≥ α log R_M,

since log(R_M/R_t)≤(M−t)log C. This proves the claimed uniform ceiling. All q labels of the full graph lie in [0,B_M), proving sharpness under the displayed translation condition.

## Consequence for variable stages

In the separated-stage setting of GrowingFieldMomentPeakLoss.md, an infinite positive critical upper peak forces a stage subsequence with **bounded aggregate radix redundancy** R_M, even when many digits have radix exactly p and only a sparse subset carry extra separation. Conversely if R_M tends to infinity, the entire infinite row has zero critical upper peak. Indeed the fresh normalized mass tends to zero uniformly for X≥L by (1); for smaller X the rounding contribution vanishes as the old endpoints tend to infinity. The assumed endpoint separation R_old=O(q), R_next≳q^h makes the normalized old contribution vanish at the next endpoint, and monotonicity bounds it throughout the following stage. In particular every fixed multiplicative premium λ>1 paid on an unbounded number of digit positions is sufficient for collapse. For p growing, the full-block rate in (2) is sharp even if those premiums occur at arbitrarily placed digits.
