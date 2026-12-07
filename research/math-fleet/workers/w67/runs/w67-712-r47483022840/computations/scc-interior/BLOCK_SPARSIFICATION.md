# Finite support reduction for a fixed side of equal light vertices

Fix \(m\ge1\). To establish the mixed square-cover inequality with coefficient \(P\ge9-3\sqrt5\) for \(m\) B vertices of equal weight \(w>0\) and arbitrarily many A vertices of individual weight at least \(w\), it suffices to establish it for at most \(m^2\) A vertices. This applies in particular to globally uniform weights. Both the orientation and the selected family on the reduced support are induced restrictions.

Assume a strict violation and normalize the threshold to one. An empty missing family has a pure cover and satisfies the sharp one-type theorem, so \(M>0\). Keeping all weight ratios fixed, vary the common scaling factor \(\lambda>0\). On \(\lambda L\le1\) the elementary two-mass Jensen inequality suffices. On \(\lambda L\ge1\) the target is one, and
\[
F(\lambda)=3\sum_v\lambda p_v(1-\lambda U_v)_+^2+P\lambda^3M
\]
tends to infinity. Its minimum on this closed half-line is less than one, is attained in its interior and has derivative zero; the squared positive part is continuously differentiable at zero. Use the minimizing weights in what follows.

Write \(D=\sum_v p_v(1-U_v)_+^2\) and \(Z=\sum_v p_v(1-U_v)_+\). Multiplying the radial derivative by the scale yields \(9D-6Z+3PM=0\), so \(2Z=3D+PM<1\). We have \(Z\ge L-AB=1-(A-1)(B-1)\) because the total weighted outgoing mass is \(AB\). If the two part masses straddle one (including equality) this gives \(Z\ge1\). If both are at most one, then \(1\le L\le2\) and \(L-AB\ge L-L^2/4\ge3/4\). Hence \(A>1\) and \(B=mw>1\), so \(k=\lceil1/w\rceil\le m\).

For each \(b\), retain at most \(k\) of its A-outneighbours, using all of them if there are fewer. Let \(S\) be the union of these retained sets. Then \(|S|\le mk\le m^2\). If a row had fewer than \(k\) neighbours its outgoing mass is unchanged. Otherwise it still has at least \(kw\ge1\) outgoing mass in \(S\). Therefore **every B deficit is unchanged**. Every retained A row keeps all its B neighbours and the same deficit. Removing the remaining A rows can only decrease the weighted variance sum \(D\) and the selected missing mass \(M\). Every surviving square has its original selected covering face. The left-hand target stays one since \(B>1\). The smaller orientation is still a strict counterexample.

At fixed threshold \(t\), without a radial assumption, the combinatorial restriction holds whenever all A atoms have weight at least \(s\ge0\) and \(ks\ge t\): one subset of size at most \(m k\) preserves \(\min(t,U_b)\) simultaneously for all \(b\). BlockSparsification.lean formalizes this finite restriction with arbitrary real weights. Radial attainment and the use of the one-type theorem remain in the mathematical proof above.

Without the hypothesis that the B atoms are equal, the same argument bounds the retained A support by \(|B|\lceil t/s\rceil\) at the stationary scale of a strict violation. The \(m^2\) bound uses equal B weights and their comparison with A weights.
