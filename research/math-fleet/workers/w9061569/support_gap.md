# Sharper finite support gap (G23)

This strengthens Section 5 of fixed_excess_completion.md without changing any graph extraction assumption. Let B be symmetric binary, order d^2-d+1, every row sum d, and E=B^2-(d-1)I-J. Suppose E is nonzero. Write S for the nonzero rows, m=|S|, p=sum_{i,j} max(E_ij,0), and r_x=sum_{i in S} B_xi.

**Theorem:** d < m <= p and p <= 2m(m-d).

Indeed E has diagonal zero, row sum zero, is symmetric and commutes with B. Thus every supported row has positive integer mass at least one, m<=p. The private-neighbor argument already proved rules out r_x=1 for x outside S. Exact counting gives sum_x r_x=dm and sum_x r_x(r_x-1)=m(m-1), since the total error over S x S vanishes. Therefore

    m(m-d) = sum_{x in S}(r_x-1)^2 + sum_{x outside S}r_x(r_x-2).

All terms are nonnegative. For x outside S with r_x=2 and supported neighbors i,j, the x-row of BE=EB gives E_i+E_j=0; the zero diagonal then implies E_ij=0. Hence a positive-error pair i,j can have common neighbors only among x in S with r_x>=2 or x outside S with r_x>=3. Counting ordered pairs, p <= sum_bad r_x(r_x-1). On the first bad set r(r-1)<=2(r-1)^2; on the second r(r-1)<=2r(r-2). This proves p<=2m(m-d), so m>d as p>0. In particular the previous linear defect threshold d<=2p can be replaced by p>=d+1. This bound is sharp for the smallest nonzero controls (minimum p-d=1). No claim that it is sharp at growing d.

Regression: support_gap_audit.py instruments the committed fixed-excess audit and checks all 34,406 nonzero matrix controls, including 11,380 two-neighbor cancellations. All passed; byte-identical replay. This stronger argument is mathematical, not yet kernel verified. The separate SparseCompletionGap.lean checks the earlier weaker bound. Neither finite lemma establishes the full Ramsey root.
