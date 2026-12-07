# Affine rounding on arbitrary correlated signed records

Choose one common \(\alpha,\beta\) as in [the modular collision theorem](AffineResidueCollisionMoments.md). Let a deterministic finite family carry nonnegative weights on records, each with at most \(k\) signed input sites. A record can depend arbitrarily on its own other coordinates. Its original integer label \(s\) is the signed sum of its sites. Write \(w_s\) for the total weight of all records of label \(s\), \(W=\sum_s w_s>0\), and \(M_*=W^2/\sum_s w_s^2\). Let \(\nu_q\) be the probability law modulo \(q\) from weighting the signed sums of the individually rounded sites. Then for every \(q\ge2\), every \(V\ge1\),
\[
 \mathbb E\sup_{E\text{ union of at most }V\text{ cyclic intervals}}
 \left|\nu_q(E)-|E|/q\right|
 \le {2kV\over q}+C_{a,b}\sqrt{q/M_*}. \tag{1}
\]
For equal weights and distinct original labels \(M_*\) is exactly the number of records. Every subfamily of a signed Cartesian product of up to three pairwise disjoint roles from a \(B_3\) row has that property, regardless of the correlations used to select it. Selection precedes drawing the affine parameters. The sets of residues in the supremum may be selected afterwards.

Thus if \(q=o(M_*)\) and \(kV=o(q)\), the discrepancy vanishes in mean. If a predetermined sequence of tests satisfies \(\sum_v q_v/M_{*,v}<\infty\) and \(k_vV_v/q_v\to0\), it vanishes on almost every single rounded row. A fixed arbitrary-budget counterexample would admit such a simultaneous representative at the cubic prices in the preceding note.

## Proof

Let the ideal residue for the record of label \(s\) be \(\lfloor\alpha s+\beta\rfloor\bmod q\), with law \(\lambda_q\). This uses the same parameters, works for negative \(s\), and gives the same ideal residue for repeated labels. Each individual rounding error \(\lfloor\alpha x+\beta\rfloor-\alpha x\) has absolute value strictly less than one apart from the harmless endpoint \(\beta=0\), where the same strict bound holds. Subtract the ideal error as well. The two integer labels consequently differ by at most \(k\). The corresponding rational signed displacement is the theorem in [SignedRoundedTransport.lean](SignedRoundedTransport.lean).

For any finite complex coefficients on arbitrary distinct integer labels \(s\), Parseval on the unit circle gives the exact second moment \(\int_0^1|\sum_s w_s e(sx)|^2 dx=\sum_s |w_s|^2\). Repeat the affine modular moment proof at exponent two. Parseval in the intercept replaces inverse Hausdorff–Young, the noncentral coefficients have square-summable tails, and the central change of variables retains the bounded reciprocal sum. This gives
\[
 \mathbb E\sum_{r\bmod q}|\lambda_q(r)-1/q|^2
 \le C_{a,b}/M_*.
\]
In particular \(\mathbb E\|\lambda_q-U_q\|_{\rm TV}^2\le C_{a,b}q/M_*\). Enlarging a union of \(V\) cyclic intervals by distance \(k\) adds at most \(2kV\) residues. Since every rounded record can move from its ideal position by at most this distance, the upper bound in (1) follows, even before taking a supremum or expectation. The lower bound follows from the same observation for the complement, which has at most \(V\) cyclic components apart from the trivial empty or full cases. Summability of the squared total variation distances proves the almost-sure version.

## A fixed matching can retain parity bias at arbitrarily large even moduli

There is one ordinary infinite integer \(B_3\) row carrying matchings of every size \(m\) such that even the fixed, equal-weight law of their pair sums has
\[
 \mathbb E\|\nu_q-U_q\|_{\rm TV}\ge {8\over9\pi^4}
\]
for every even \(q\), with \(\alpha\) uniform on \([4,6]\) and \(\beta\) uniform on \([0,1)\). All the original pair-sum labels in each matching are distinct. This remains true for any sequence of growing even \(q=o(m)\). It rules out a uniform total-variation extension of the Cartesian-product theorem to arbitrary matchings.

Use successive blocks of unused base-16 positions. For the block of size \(m\), choose \(m\) distinct private powers \(y_i=16^{d_i}\) followed by a new larger power \(L\). Include \(y_i\) and \(x_i=L-3y_i\) for each \(i\). In a difference of two triple sums, the coefficient on a private digit is \(\Delta n_y-3\Delta n_x\), with absolute value at most 12. The center digit carries a coefficient of absolute value at most 3. All digits have absolute value less than 16, hence equality forces each signed digit to vanish by successive reduction modulo 16. If \(\Delta n_x\ne0\), the relation \(\Delta n_y=3\Delta n_x\) requires at least four entries on one side. Thus every multiplicity agrees. The union over all blocks is locally finite, and the original labels \(x_i+y_i=L-2y_i\) in each matching are distinct.

Put \(g(t)=(-1)^{\lfloor t\rfloor}\), of period two, and \(Z=\sum_i g(\alpha y_i+\beta)g(\alpha x_i+\beta)\). Project onto the unit-modulus character \(e((L\alpha+4\beta)/2)\). The integrand after multiplication by the conjugate character has period one in \(\beta\); averaging over \([0,2)\) gives the same integral. On the two-dimensional torus of period two, \(\alpha\bmod2,\beta\bmod2\) are now uniform. For a fixed \(i\) their integer linear images \(t=y_i\alpha+\beta\), \(s=x_i\alpha+\beta\) are independent uniform coordinates, since the matrix has nonzero determinant. The relation \(3t+s=L\alpha+4\beta\) gives the projection coefficient of this pair as
\[
 \left({1\over2}\int_0^2g(t)e(-3t/2)\,dt\right)
 \left({1\over2}\int_0^2g(s)e(-s/2)\,ds\right)
 =-{4\over3\pi^2}.
\]
Consequently \(\mathbb E|Z/m|^2\ge16/(9\pi^4)\). Since \(|Z/m|\le1\), the expected absolute value has the same lower bound. Parity is a character of every even modulus, so the discrepancy on the even residues is \(|Z|/(2m)\). This test has \(q/2\) cyclic components; it is compatible with (1). The example is sparse and supplies no bounded-cubic counterexample to Erdős 41.

The companion integer check covers 12,240 unions of cyclic cells, equal-weight records with negative original labels, and the first eight blocks of the matching construction. The latter have 72 sites and 64,824 different unordered triple sums.
