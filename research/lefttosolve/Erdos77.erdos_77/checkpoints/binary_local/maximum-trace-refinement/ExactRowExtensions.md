# How much fixed-row information can an oscillating Pascal array preserve?

Use zero-based orders and write \(U(a,b)=R(a+1,b+1)\), \(P(a,b)=1+ab\), \(E=U-P\). The disjoint-clique construction gives \(U(a,b)\ge P(a,b)\). Joining a critical coloring to a clique gives each Pascal-coordinate increment of \(U\) at least the corresponding increment of \(P\). Thus \(E\) increases in both variables. The genuine Ramsey upper recurrence gives
\[
 E(a+1,b+1)\le E(a,b+1)+E(a+1,b)+ab.
\]
Also \(E(a,0)=E(0,b)=0\).

Fix an arbitrary finite \(M\). The following symmetric integer array satisfies the genuine Pascal upper bound and both clique-join increments. Every entry of each of the first \(M+1\) rows and columns agrees with the corresponding actual Ramsey number. On each remaining fixed row it agrees with the true Ramsey sequence to relative error tending to zero in natural density and has all the same normalized liminf and limsup constants under fixed-shift-insensitive normalizations. Its diagonal root still has liminf \(25/16\) and limsup \(49/16\), and it satisfies the proportional-distance tests proved from critical graph incidence.

**The oscillating term.** In the accompanying logarithmic construction keep the same geometric slopes and thresholds \(T_j=2^{2^j}\). Replace \(L_j(m)\) by \(\max(1,m/T_j)\). The relative increment of each denominator is at most \((m+1)/m\). Both join bounds and Pascal continue to hold. There are \(O(\log\log m)\) active factors, each at most \(m\), so their total logarithmic cost is \(O(\log m\,\log\log m)=o(m)\). Thus the two diagonal rates and the shifted-to-central lower bound survive. For any fixed \(a\) the \(i\)-th term, \(2\le i\le a\), is eventually bounded by a constant (depending on \(a\)) times \(b^i b^{-(i-1)}=b\). Consequently \(F(a,b)=O_a(b)\). For \(a\ge2\), \(U(a,b)\ge R(3,b+1)\), and the classical triangle-free Ramsey lower bound gives \(R(3,b+1)/b\to\infty\). Hence \(\lceil F(a,b)\rceil\le U(a,b)\) on every fixed row for all sufficiently large \(b\). A single positive rational \(w_2\) can make this hold for every \(b\) simultaneously on all the finitely many rows \(a\le M\). Indeed one first takes \(w_2=1/64\) to determine a uniform finite exceptional box, then shrinks \(w_2\) there; the positive gap \(E(a,b)\ge1\) for \(a,b\ge2\) follows from \(R(3,3)=6\) and monotonicity of the surplus. Rows \(a=0,1\) already agree exactly.

**Two extensions from actual Ramsey rows.** For each \(s\ge1\) set \(\lambda_s=1\) for \(s\le M\), and \(\lambda_s=2^{-s^2}\) otherwise. Include both orientations of the following two arrays as well as \(F\):
\[
 A_s(a,b)=P(a,b)+\lambda_s E(\min(a,s),b),\qquad
 D_s(a,b)=P(a,b)+E(\min(a,s),(b-T_s)_+).
\]
Define \(H\) as the ceiling of their pointwise supremum. At a given finite cell the supremum is a maximum: beyond \(s\ge\max(a,b,M)\) the first surplus stays fixed and its multiplier decreases, and the delayed surplus vanishes for \(T_s>b\). Every extension lies below \(U\), by surplus monotonicity. Every surplus in the display also increases in both coordinates, so the join lower bounds hold. The first extension is a convex mixture of the baseline and the clipped-surplus extension. Inside the cap the latter inherits the genuine recurrence. Outside the cap, one predecessor already contains the whole surplus. For the delayed extension inside the cap with \(b>T_s\), the genuine surplus recurrence needs only the baseline slack \((a-1)(b-T_s-1)\) at the current cell \((a,b)\); the true baseline supplies \((a-1)(b-1)\). When \(b\le T_s\) the surplus is zero. Thus the ceiling and maximum preserve both joins and Pascal.

For \(a\le M\), the term with \(s=M\) equals \(U(a,b)\) for all \(b\), while every term including \(\lceil F\rceil\) is at most \(U\). This proves exact agreement on all those infinite rows and, by symmetry, columns. For each other fixed \(a\ge1\), eventually in \(b\),
\[
 \lambda_a U(a,b)\le H(a,b)\le U(a,b),\qquad
 U(a,b-T_a)+aT_a\le H(a,b).
\]
The latter holds for \(b\ge T_a\). It follows that \(H(a,b)/g(b)\) and \(U(a,b)/g(b)\) have identical liminf and limsup for every positive \(g\) with \(g(b-T_a)/g(b)\to1\). In particular this transfers all polynomial and logarithmic asymptotic upper/lower constants on every fixed row without knowing their values.

For \(\epsilon>0\), an index where \(H(a,b)<U(a,b)/(1+\epsilon)\) must satisfy \(U(a,b)/U(a,b-T_a)>1+\epsilon\). Summing the logarithms of the latter ratios up to \(N\) telescopes to at most \(T_a\log U(a,N)\). The Erdős–Szekeres bound gives \(U(a,N)\le (N+a)^a\) for every fixed \(a\ge1\). The number of exceptional indices is therefore \(O_{a,\epsilon}(\log N)\), including the finite initial segment. This yields the stated relative agreement in natural density.

**Diagonal size of the extensions.** At \((n,n)\) the undamped finite caps are polynomial in \(n\). For \(s>M\), Erdős–Szekeres bounds the remaining surplus by \(2^{-s^2}(2n)^s\); its supremum is at most \(\exp((\log(2n))^2/(4\log 2))\). In the delayed terms only \(s=O(\log\log n)\) are active, and their total contribution is bounded by \(\exp(O(\log n\,\log\log n))\). Every added term has subexponential diagonal growth. The oscillating binomial term eventually determines the complete diagonal. The off-diagonal extensions can only increase the entries tested by its lower proportional comparison. This proves the claims simultaneously.

The construction is an abstract obstruction. It does not show oscillation for any true diagonal Ramsey sequence and does not impose all the graph constraints defining actual critical colorings.

## Full fixed-row consequence from Erdős 1014

For an actual fixed integer k≥3, the theorem on consecutive off-diagonal Ramsey numbers gives R(k,l+1)/R(k,l)→1. For k=2 the formula R(2,l)=l suffices. Telescoping any fixed number of consecutive ratios gives U(a,b−T_a)/U(a,b)→1. Applying the two-sided shifted row bound in this memo therefore upgrades relative agreement on a density-one set to H(a,b)/U(a,b)→1 along the whole fixed row. The same upgrade applies to the join/product closure where its error was proved o(U(a,b)). The constants and eventual thresholds in the cited quantitative variant depend on the fixed k. This supplies no uniform specialization to k=l.

References: OpenAI, *On the ratio of R(k,l) and R(k,l+1)*, Theorem 1, https://cdn.openai.com/pdf/6dc7175d-d9e7-4b8d-96b8-48fe5798cd5b/Ramsey.pdf. The quantitative catalogue variant carries @Masterlincs' signed November 27 certificate at https://lefttosolve.com/p/Erdos1014.erdos_1014.variants.upper_bound. The independent original ordinary-limit Lean formalization is credited by Formal Conjectures at https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos1014.lean.
