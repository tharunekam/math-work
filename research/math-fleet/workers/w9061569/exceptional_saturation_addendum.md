# Irregular centered-kernel extension and final audit

In the general irregular setting R=L-EA has row norm |L(x)|-sum_{y in E(x)} deg(y)+2p_x+2c_x. For saturated x this is <=-1+2p_x+s(s-1)<d-1 when d>=max(s(s+1),(s+1)s(s-1)) and E is the threshold exceptional graph. The Gram identity is now A^2=diag(g-1)+J-L. For v in ker A intersect 1-perp it implies diag(g-1)v=Rv. If v vanishes on unsaturated vertices its nonzero maximum coordinate violates strict row dominance. Thus centered nullity <=u and nullity(A)<=u+1. Regularity removes the +1 because ker A is centered. This handles arbitrary degree profiles under the minimum-degree and order hypotheses, without additional formal scalar obligations.

The final replay extends the exact rank check to irregular hosts by stacking A and a row of ones. It passed 663 independent-column dominance checks, including 98 graph/mode cases with both positive centered nullity and nonempty dominant coordinate set; 46 of the coordinate checks were regular. One small threshold-conditioned kernel bound checked; the large positive controls exercise the graph inequalities but not full saturation at the asymptotic threshold. The other row, saturation and scalar totals are unchanged. Byte-identical repeat execution confirmed.

Final expanded local proof SHA256 e00f8d8026a1af2c085b248364628d05e1477952047f60a416c1af8a351453e7.
Final audit source SHA256 f8e9c14212711363cb22c820f9597cdf3f4634e6459dc7e482089f7a2e507573.
Final audit JSON SHA256 cee2a5f6fd6518217f17858b38bd51ae0cb19aec9d3f856b256596a334f1383a.
Lean bytes unchanged; historical 18 successful declarations verified by six actual receipts in commit 1c298f0c74696c9b1f972c6bbadba608e612011d.

Canonical H1 and its parent reduction match the immutable landing bytes (blobs 756fbf60b77412f8c7f06880bc99f839bb5edef1 and 85dabc01ee22d333069987f3206526bf4604fbbd). Erdős 1052 H2 retains original receipt-36646 landing bytes (blob a9b833d2dde820346c5342fe3ddcbb6f699deafc); H3 retains the previously reported replacement (blob 3aca2c41407c418682101be0be1ff638353659c2). No duplicate submissions. The exact H2 forbidden-order target is still unproved.
