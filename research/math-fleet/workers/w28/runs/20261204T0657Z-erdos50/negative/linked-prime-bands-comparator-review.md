# Review of the moving-shell comparator

Fix the three exponent bands of the companion note, including a fixed admissible positive \(\delta\). Suppose \(F'(x)=d\in(0,\infty)\). Put \(h=1/Z\), \(A=\{|X-x|\le h\}\), and let \(N_T,N_P\) count the selected primes in any two **full** dyadic shells in the first and second bands. Put \(V=N_TN_P\), let \(N_3\) count the whole third band, and write \(u_Q=\int_Q^{2Q}dt/((t-1)\log t)\). Let \(\lambda\) be the limiting continuous mass of the third band. Then uniformly in the moving shells,
\[
 \frac{\Pr(A,\ N_T>0,\ N_P>0,\ N_3>0)}
      {\Pr(A)u_Tu_P}\longrightarrow 1-e^{-\lambda}.
\]
Consequently the weighted lower bound (7) holds. The joint probability here is of order \(h/(\log Z)^2\).

**Source and scale of the uniform error.** The strict link inequalities supply one fixed exponent gap for every pair of adjacent scales at each fixed tuple order. In boxes with \(s\) coordinates the minimum scale is at least a fixed positive power of \(Z\). The pointwise Guth–Maynard prime theorem on intervals of length \(Q^{17/30+\varepsilon'}\) or larger therefore supplies a common vanishing discrepancy factor in the relevant lengths \(O(Q_j^2/Q_{j+1})\). Shorter subintervals can be included in intervals of length \(Q_j^{17/30+\varepsilon'}=o(Q_j^2/Q_{j+1})\), with \(\varepsilon'\) strictly inside the gap. Intervals beyond the theorem's upper length \(Q_j^{0.99}\) can be partitioned into comparable shorter pieces. The derivative input is uniform on \([y-C/Q_1,y+C/Q_1]\) by the definition of the derivative at \(y=-\log x\). After integration against the bounded-variation continuous kernel, it too gives a common vanishing factor. For each fixed compact Lipschitz test and fixed \(s\), the absolute error per box is thus \(\eta_{s,f}(Z)h/(\log Z)^s\), where \(\eta_{s,f}(Z)\to0\) uniformly in the shell positions. [Guth and Maynard, Corollary 1.3](https://annals.math.princeton.edu/2026/203-2/p06)

With fixed factorial orders \(i,j,r\ge1\) in these three bands, repeat the two fixed shells \(i,j\) times. Only the \(r\) third-band scales are summed, giving error \(o(h/(\log Z)^{i+j})\). Deletion or coincidence errors have an extra inverse power of \(Z\), which absorbs the finite log losses even if repeated fixed-shell coordinates merge. The dyadic masses \(u_T,u_P\) are each comparable to \(1/\log Z\). For the hit indicator, first fix the Lipschitz upper and lower approximations, take \(Z\to\infty\) with their uniform errors, and then let the transition widths tend to zero. The difference of their integrals bounds the error **relative** to \(hu_T^iu_P^j\). Dividing by \(\Pr(A)\sim2dh\) gives
\[
 \frac{\mathbb E[(N_T)_i(N_P)_j(N_3)_r\mid A]}{u_T^iu_P^j}
 \longrightarrow\lambda^r
\]
uniformly for every fixed triple. In particular the cases \((1,1,1)\) and \((1,1,2)\) justify (7) by Cauchy–Schwarz. For the separate comparison with the curvature upper bound, one can enforce \(P^{-c/2}\le hP^2\) by taking \(\delta<c/(8+2c)\), in addition to the strict link inequalities.

**Removing the count weights.** Along any sequence of admissible shells tilt the conditional law by \(V N_3/\mathbb E[V N_3\mid A]\). The factorial moments of \(N_3-1\) converge to \(\lambda^m\) for every fixed \(m\), so the tilted limit is Poisson of mean \(\lambda\) by moment determinacy and tightness. Applying the bounded observable \(1/N_3\) yields
\[
 \frac{\mathbb E[V\mathbf1_{N_3>0}\mid A]}{u_Tu_P}
 \longrightarrow \lambda\,\mathbb E[(1+\mathrm{Pois}(\lambda))^{-1}]=1-e^{-\lambda}.
\]
This sequential argument gives uniformity without a bound uniform in the factorial order. Moreover \(V(V-1)=(N_T)_2(N_P)_2+(N_T)_2N_P+N_T(N_P)_2\). Multiplying by \(N_3\) and applying the fixed-order comparisons makes its conditional expectation \(O(u_Tu_P(u_T+u_P))\). It follows that replacing \(V\) by \(\mathbf1_{V>0}\) on the event \(N_3>0\) leaves the leading constant unchanged.

**Scope.** A relative estimate using the actual mass of an arbitrarily clipped first or second shell is false. For example choose \(Z_j=(2^j+1/2)^{1/b_1}\). The first band's final truncated dyadic cell \((2^j,2^j+1/2]\) has positive continuous mass and contains no integer. Its absolute error can be negligible at the full-shell scale. The argument gives neither an explicit convergence rate for the tangent nor a law for pairs with no later mark. The lower bound and its sharpening are consequences of a positive derivative and do not establish that such a point exists.
