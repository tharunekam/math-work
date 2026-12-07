# Separation of complete excursions in the Ramsey exponential rate

Let $R_n=R(n,n)$, $y_n=\log R_n/n$, and $C=\log 68$. The verified graph bound $R_n\le68^{n-m}R_m$ for $256\le m\le n$, together with monotonicity of $R_n$, gives
\[
m y_m\le n y_n\le m y_m+(n-m)C.
\]
Consequently any section $y_m\le a$, $y_n\ge b$, $y_t\le a$ with $256\le m\le n\le t$ satisfies
\[
m(C-a)\le n(C-b),\qquad nb\le ta.
\]
Both directions constrain the separation of repeated excursions. For $0<a<b<C$, the index of the $s$-th return to the lower level is at least its initial index times
\[
\left(\frac{b(C-a)}{a(C-b)}\right)^s.
\]
For the concrete levels $a=\log 2$ and $b=\log 3$, the lower factor per complete excursion is approximately $1.79088000385$. This gives an explicit logarithmic bound on the number of complete low–high–low excursions below any fixed ending index. Arbitrarily widely separated excursions still satisfy this constraint.

The Lean source imports the original accepted RamseyDrift module and the canonical factor-68 proof. It records the two-sided bound, one complete excursion and induction over an arbitrary chain of excursions with no real division in the inequalities.
