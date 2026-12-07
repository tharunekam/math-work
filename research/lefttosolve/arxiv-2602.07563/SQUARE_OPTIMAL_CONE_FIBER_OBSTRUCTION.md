# Actual square optimality fibers have complex zeros near every negative real point

Fix \(A>0\), and let \(M\) be the diagonal perfect matching of the \(k\times k\) square. Condition on \(M\) being the minimizing matching and additionally on all off-diagonal edge costs \(Y\). There is a constant \(c_A\) such that, for every sufficiently large \(k\), a positive-probability open set of off-diagonal boards has a conditional scalar transform with a zero in
\[
                         |u+A|\le c_A/\sqrt{k},\qquad u=z/k.             \tag{1}
\]
Thus a fixed negative-real complex neighborhood cannot follow from a pointwise nonvanishing assertion on every off-diagonal fiber of the actual selected-matching cone. The full selected-matching law averages over \(Y\); by symmetry its marginal is the physical matching law. This result concerns the conditional fibers and gives no zero of that marginal.

## An exact simplex fiber on an open set

Represent each off-diagonal entry \(Y_{ij}\) as a directed arc from \(i\) to \(j\). Fix a directed Hamiltonian cycle. Write \(B\) for the sum of its \(k\) arc costs and require every off-cycle off-diagonal entry to exceed \(B\). This is a nonempty open family of positive off-diagonal boards for any prescribed nonempty open interval of \(B>0\). With diagonal costs \(a_i\ge0\), the competing Hamiltonian assignment imposes \(\sum_i a_i\le B\). Every other nonidentity permutation uses at least one off-diagonal arc outside this cycle: any nontrivial directed cycle assembled entirely from the specified Hamiltonian arcs must contain all \(k\) of them. If \(\sum_i a_i\le B\), any such different permutation costs more than \(B\). Consequently the selected-matching fiber is precisely the simplex \(\sum_i a_i\le B\), up to null tie boundaries. Every board in this family has positive conditional probability for the event that \(M\) wins, since its simplex has positive volume. The family therefore has positive probability both before and after conditioning on that event.

On this fiber the transform's unnormalized value is
\[
    \frac{1}{(k-1)!}\int_0^B t^{k-1}e^{-(1-z)t}\,dt .                  \tag{2}
\]
Normalization at \(z=0\) is strictly positive. The dependence on \(Y\) in the zeros of (2) enters only through its real scale \(B\).

## A complex zero at the endpoint saddle

Put \(1-z=(k+w\sqrt{k})/B\). With \(t=B(1-y/\sqrt{k})\), multiplying the integral in (2) by the nonzero factor \(\sqrt{k}e^{k+w\sqrt{k}}/B^k\) gives
\[
 J_k(w)=\int_0^{\sqrt{k}}(1-y/\sqrt{k})^{k-1}
                         e^{\sqrt{k}y+wy}\,dy
       \longrightarrow J(w)=\int_0^\infty e^{-y^2/2+wy}\,dy.
\]
Here the factorial is immaterial and omitted in this rescaling. The convergence is locally uniform in \(w\). Indeed the exponent without \(wy\) converges pointwise to \(-y^2/2\); the inequality \(\log(1-t)\le-t-t^2/2\) bounds it above by \(y/\sqrt{k}-(1-1/k)y^2/2\le y-y^2/4\) for \(k\ge2\). This also supplies an integrable uniform bound on compact \(w\)-sets.

The entire function \(J\) has a nonreal zero. It is positive on the real axis, and \(|J(w)|\le\sqrt{2\pi}\exp(|w|^2/2)\) shows it has order at most two. If \(J\) were zero-free, Hadamard factorization would make \(J=\exp P\) for a polynomial \(P\) of degree at most two. But \(T J(-T)\to1\) as \(T\to\infty\), by substituting \(y=v/T\) and dominated convergence. The modulus of an exponential of a polynomial has no such reciprocal decay along the negative real axis. Finally differentiation and integration by parts give \(J'(w)=1+wJ(w)\), so every zero is simple. Fix one zero \(w_*\). By Rouché, \(J_k\) has zeros \(w_k\to w_*\).

Let \(B_0=k/(1+Ak)\). If \(|B/B_0-1|<1/\sqrt{k}\), then the zero
\[
                 u=\frac1k-\frac{1+w_k/\sqrt{k}}{B}
\]
satisfies (1) by boundedness of \(w_k\) and \(B_0^{-1}=A+1/k\). This is a nonempty open restriction on the Hamiltonian arc sum, so the simplex construction proves the assertion. For \(0<A<1\), these conditional zeros are inside the unit disk for all sufficiently large \(k\).
