# Full-simplex bounds from the five-cycle faces

For a loopless triangle-free graph put \(E(x)=\sum_{\{i,j\}\in E}x_ix_j\). Given a probability weighting \(w\), let \(m(w)\) be the minimum of \(E(s)\) over \(0\leq s\leq w\) with total mass \(1/2\).

## A triangle-free transfer estimate

Define \(\eta(t)=t(1/2-t)\) on \([0,1/4]\) and \(\eta(t)=1/16\) on \([1/4,\infty)\). Any two probability weightings of the same triangle-free graph satisfy
\[
 |m(w)-m(w')|\leq\eta\big(\|w-w'\|_1/2\big).
\]
Take a minimizing half \(s\) at \(w\) and retain \(r_i=\min(s_i,w'_i)\). Its lost mass \(\epsilon=\sum_i(s_i-w'_i)_+\) is at most the total variation distance. Fill available capacities at \(w'\) with mass \(a\) of total \(\epsilon\) to obtain a half \(r+a\). Let \(\alpha\) be the maximum weight of an independent set under \(a\). Each original neighborhood is independent, so the interaction between \(r\) and \(a\) is at most \((1/2-\epsilon)\alpha\). Choose an independent set of \(a\)-weight \(\alpha\). Every edge meets its complement, so summing the \(a\)-weighted degrees over that complement bounds \(E(a)\) by \((\epsilon-\alpha)\alpha\). As \(E(r)\leq E(s)\), the total increase is at most \(\alpha(1/2-\alpha)\). Its maximum on \(0\leq\alpha\leq\epsilon\) is \(\eta(\epsilon)\). The function is nondecreasing and the argument applies in both directions.

The increase bound is sharp for a prescribed retained and added part. For \(0\leq\epsilon\leq1/4\), put retained mass \(1/2-\epsilon\) at one endpoint of an edge and all added mass at the other. For \(1/4\leq\epsilon\leq1/2\), put retained mass \(1/2-\epsilon\) at one endpoint, add \(\epsilon-1/4\) there and add \(1/4\) at the other endpoint. Both choices realize exactly \(\eta(\epsilon)\).

## Optimizing the five-cycle completion

Choose one of the 56 maximal \(C_5\)-homomorphic sets \(S\) of the original thirteen-vertex graph and its recorded map. Write \(c_i\) for the five class masses under \(w\) and \(\delta=1-\sum c_i\) for the outside mass. All five classes exist. Moving all outside weight into \(S\) can realize any \(a_i\geq c_i\) with total one, at exactly \(\delta\) total variation.

Over all such completions, the smallest value of the exact five-cycle minimum is
\[
 \min_i (1/2-\delta-c_i-c_{i+2})_+\min(c_i,c_{i+2}).
\]
For each fixed \(i\) both factors in the cycle formula at \(a\) are bounded below by the corresponding factors displayed here. Placing all of \(\delta\) in the larger of the two classes attains both lower bounds simultaneously. The minimum commutes with the finite choice of \(i\).

For any of the 56 maps and any cyclic index \(i\), put \(s=c_i+c_{i+2}\). On the full original simplex one has
\[
 m(w)\leq (1/2-\delta-s)_+\min(c_i,c_{i+2})
       +\eta\big(\min\{\delta,(1/2-s)_+\}\big).
\]
One may minimize over the 280 choices. If \(s+\delta<1/2\), choose the completion above. Lift a minimum cycle half by the five-class homomorphism and apply the transfer estimate to return to \(w\). If \(s\geq1/2\), the original two classes already contain an independent half. In the remaining case \(s<1/2\leq s+\delta\), keep all the mass on these two independent classes and add just \(1/2-s\) from outside \(S\). The one-sided increase estimate applies directly.

For example, normalize the thirteen positive integer weights
\[
 (156,494,126,531,689,1,147,124,2,146,122,1,3)
\]
by their sum. They have no independent half. The new estimate bounds their minimum energy by \(515392/103388224<1/50\). The exact minimum from the original full-set-and-pivot endpoints is \(376096/103388224>0\).

Run the adjacent checker with Node. It reads the existing maps and verifies them against the original adjacency guard. It exhausts 184,755 integral capacity completions grouped into 8,007 inputs, then compares the full-simplex bound with the exact original half minima for 600 strictly positive rational weightings. For 128 of these the exact minimum is positive and the new bound is strictly below \(1/50\). The argument above applies to real weightings.
