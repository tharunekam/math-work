# Independent review of the two-sided first-crossing criterion

Fix \(0<x<1\) and finite proposed derivatives \(l,r\ge0\). For the crossing measure defined by its arithmetic atoms \((q,s_m)\), the two limits
\[
 S(h)/(h\log(1/h))\to e^\gamma l,\qquad
 q^2M(q)C_q\to xr\quad(q\text{ prime})
\]
are jointly equivalent to the left and right derivatives \(l,r\). This is a paper result and allows zero or unequal derivatives.

The equality \(q^2M(q)C_q=J_q^+(x)\) is exact. The original prefix must lie in \([x,xq/(q-1))\), then prime \(q\) must be selected. Its selection probability is \(1/q\), and the prefix probability over that interval is \(J_q^+(x)/q\). The arithmetic cylinder gives the same probability \(M(q)C_q\), so both endpoint conventions and both factors \(q\) agree.

For the converse, the overshoot limit gives the finite left derivative by the separate first-crossing argument. It also bounds \(J_q^-\): conditional on a pre-\(q\) prefix in \([x(1-1/q),x)\), the tail after that prefix costs at most \(1/q\) with probability at least \(1/2\) for large \(q\). The resulting observation lies between \(x-(x+1)/q\) and \(x\), whose mass is \(O(1/q)\). The fibre limit independently bounds \(J_q^+\). Together these bounds give finite upper two-sided density by the finite-prime bootstrap. In every subsequential tangent of the final law, the negative half-line now has density \(l\) and \(0\) is atomless. Coupling the pre-\(q\) prefix at scale \(q\) transfers the mass of \([-x,0)\), giving \(J_q^-\to xl\). With \(J_q^+\to xr\) this identifies the right derivative via the two-sided finite-prime criterion. The forward argument uses the possibly different constant densities on the two halves of the tangent.

The uniform-overshoot comparison \(B(h)\) has the claimed leading constant under the positive fibre limit. In particular \(C_q\sim e^\gamma xd\log q/q^2\), and partial summation with the prime number theorem gives \(\sum_{q>Y} C_q\sim e^\gamma xd/Y\). At \(Y=x/h\) the tail is \(O(h)\) while the contribution below \(Y\) is asymptotic to \(e^\gamma d h\log(1/h)\). A finite fibre limit already ensures \(\sum_q C_q<\infty\), since there are only finitely many prefix configurations for each fixed \(q\). The proof of the derivative equivalence uses both marginals; a fibre limit alone has not been shown to determine the right derivative. The rational defect tests also follow directly from \(s_m=(L-qk)/(bnq)\).

