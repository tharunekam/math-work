# Integer roundings of the cubic Bose–Chowla construction

Let \(A_q\) be the canonical representatives of the cubic Bose–Chowla set in \([0,M-1]\), \(M=q^3-1\). For arbitrary real offsets \(\beta_q\), set \(F_q(n)=\lfloor s_q n+\beta_q\rfloor\), where \(s_q\to s\) and \(0<s<1\). A thinning \(U_q\subseteq A_q\) may depend on \(q\), on the generator and on the rounding map. If its rounded image has unique three-term multiset sums as integers, then
\[
 \limsup_{q\to\infty}|F_q(U_q)|^3/(s_q M)<1.
\]
The constant for fixed irrational \(s\) is at most \(1/3\). If \(s=Q/P\) in lowest terms, \(0<Q<P\), a valid bound is the maximum of \(1/3\) and the periodic bound
\[
 \min\!\left\{
 \max\!\left[(1+1/(2(P-1)))^{-2},\, (1+(P-1)/(4P))^{-1}\right],\
 (1+2/Q)/3
 \right\}<1.
\]
On macroscopic output intervals of relative width \(w\), multiply these bounds by \(w^2\). The assertions use the finite-field splitting estimates described in both companion manuscripts. [Periodic rounding](BosePeriodicRounding.md) · [Nonresonant rounding](NonresonantRounding.md)

To prove this, take a subsequence attaining the desired limsup. For irrational \(s\), condition (1) of the nonresonant result is automatic. If \(s=Q/P\), pass to a further subsequence on which \(|M(s_q-Q/P)|\to\infty\) or stays bounded. In the first case \(M\|k s_q\|\to\infty\) for every fixed \(k\ne0\). Indeed, if \(P\) divides \(k\), then eventually \(\|k s_q\|=|k||s_q-Q/P|\); otherwise it is bounded away from zero. Apply the nonresonant theorem.

In the bounded case first discard the integer part of \(\beta_q\), which translates all images equally. Write \(\eta_q=M(s_q-Q/P)\), and for \(n=P l+r,\ 0\le r<P\) put \(u=n/M\). Then exactly
\[
 F_q(n)=Ql+\left\lfloor Qr/P+\beta_q+\eta_q u\right\rfloor .
\]
For each of the finitely many residues the digit as a function of \(u\) is bounded, integer valued and has uniformly boundedly many jumps. Pass to a subsequence on which all jump counts and locations converge and the bounded digit values stabilize on each open complementary component of the limiting cuts. More precisely, on each compact subinterval of that component the digit vectors are exactly constant for all sufficiently large \(q\), by convergence of the jump locations and passage to a subsequence at one interior test point. This argument includes limiting integral ties: moving cuts are included in the list, and an actual floor at an exact tie has a fixed integer value.

Almost every physical center now has a neighborhood on which the marks obey one fixed period-\(P\), drift-\(Q\) rule. Apply the local digit packing inequalities from the periodic manuscript in boxes contained in this neighborhood. The bounds are uniform in the digit offsets and the kept empirical measure on subsequences. The finitely many cuts have zero limiting mark mass by Katz height equidistribution. Integrating the local bounds gives the claimed constant and window factor. For \(s=1\) the elementary global bound is one because \(|U_q|\le q\); the stronger \(1/3\) still holds when \(M(1-s_q)\to+\infty\).

This rules out a supercritical integer family obtained by applying a single affine floor rounding to these canonical representatives and thinning them, at every limiting slope bounded away from zero. The unrestricted Erdős upper bound also covers integer sets with no such representation.
