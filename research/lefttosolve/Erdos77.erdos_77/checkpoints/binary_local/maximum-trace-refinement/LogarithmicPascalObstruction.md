# Oscillating Pascal arrays with fixed-row logarithmic savings

Let \(a=k-1\), \(b=\ell-1\) and \(m=\max(a,b)\). Fix \(w_0=w_1=1\) and a positive rational \(w_2\le1/64\). Starting at \(i=3\), let \(w_i/w_{i-1}\) alternate between \(9/16\) and \(1/16\) on successive intervals with endpoints \(4,16,256,65536,\ldots\). These positive rational weights decrease. For \(j\ge2\) put
\[
T_j=2^{2^j},\qquad
L_j(m)=1+\sum_{T_j\le t<m}\frac1t,\qquad
w_i(m)=w_i\prod_{j=2}^{i}L_j(m)^{-1}.
\]
An empty product is one. Define the real array
\[
F(a,b)=\sum_{i\ge0}w_i(m){a\choose i}{b\choose i}.
\]

**Pascal and join increments.** For each fixed \(m\), the coefficients decrease in \(i\). Expanding both factors by Pascal shows that the interior defect \(F(a,b)-F(a-1,b)-F(a,b-1)\), with every weight taken at the same \(m\), equals
\(\sum_{i\ge0}(w_{i+1}(m)-w_i(m)){a-1\choose i}{b-1\choose i}\le0\).
An actual predecessor uses \(m\) or \(m-1\). Moving to \(m-1\) only increases weights, so the Pascal inequality holds for the varying array as well.

For \(m\ge1\), \(L_j(m+1)/L_j(m)\le1+1/m\). Thus \(w_i(m+1)/w_i(m)\ge(m/(m+1))^{i-1}\) for \(i\ge2\). At most one maximum coordinate increases. For every \(2\le i\le m\), Bernoulli's inequality gives \((m/(m+1))^{i-1}\ge 1-(i-1)/(m+1)>(m+1-i)/(m+1)\), which compensates for the entire change of weight using just the growing binomial coefficient. The newly positive coefficient at \(i=m+1\) is harmless. The combined \(i=0,1\) terms equal \(1+ab\). Consequently increasing \(a\) by one gains at least \(b\), and increasing \(b\) gains at least \(a\), just as in the clique-join lower bounds for actual Ramsey numbers. Taking ceilings preserves all these integral inequalities.

**Any fixed seed.** For any prescribed \(M\), the positive gap between the actual \(R(a+1,b+1)\) and \(1+ab\) for \(a,b\ge2\) follows from \(R(3,3)=6\) and the join increments. Let \(x=\min(a,M-1)\), \(y=\min(b,M-1)\). Choose \(w_2\) small enough for \(\lceil F\rceil\le R\) on that finite square, and take
\[
H(a,b)=\max\{\lceil F(a,b)\rceil,\ 1+ab+R(x+1,y+1)-1-xy\}.
\]
The second component agrees with the genuine seed inside the square. Its surplus is nondecreasing in each coordinate by the genuine join increments. The Pascal inequality inside the square is the genuine recurrence. Outside the square, at least one predecessor has the same surplus as the current entry and the elementary baseline has nonpositive Pascal defect. The maximum preserves Pascal and the two join increments. The first two rows have their exact values \(1,b+1\).

**Fixed rows.** For each fixed \(a\ge2\) and \(b\to\infty\), every \(L_j(b)\), \(2\le j\le a\), is asymptotic to \(\log b\). The \(i=a\) term eventually dominates the other finitely many terms as well as the linear seed correction. Hence
\[
H(a,b)\sim\frac{w_a}{a!}\frac{b^a}{(\log b)^{a-1}}.
\]
This has the order of the classical fixed-clique upper profile \(R(k,t)=O_k(t^{k-1}/(\log t)^{k-2})\), including the logarithmic saving for triangles. Matching an order bound places no requirement on its sharp constant or on compatibility with further graph constraints.

**Diagonal oscillation.** On the diagonal of degree \(n\), at most \(O(\log\log n)\) factors \(L_j\) exceed one and each is at most \(2+\log n\). Uniformly for \(i\le n\), logarithmic attenuation is \(O((\log\log n)^2)=o(n)\). For a constant slope \(\lambda\), Cauchy–Schwarz and the binomial theorem put \(\sum_i\lambda^i{n\choose i}^2\) between \((1+\sqrt\lambda)^{2n}/(n+1)\) and \((1+\sqrt\lambda)^{2n}\). All unattenuated weights are between fixed positive multiples of \((1/16)^i\) and \((9/16)^i\). Along the endpoints \(n=N_{h+1}=N_h^2\) of a slope-\(\lambda\) block, every weight agrees with \(\lambda^i\) to within a multiplicative \(\exp(O(N_h))\), uniformly for \(0\le i\le n\). The ceiling and clipped correction have subexponential effect there. The diagonal root therefore has liminf \(25/16\) and limsup \(49/16\). Since \(49/16>3\), infinitely many consecutive diagonal ratios exceed three. Both values lie between the classical first-moment lower bound and the reported eventual upper bases 3.49135655 and 3.4451.

**Growing off-diagonal distances.** With weights frozen at \(n\), the ratio of the \(i\)-th shifted binomial mass \({n-r\choose i}{n+1\choose i}\) to \({n\choose i}^2\) decreases with \(i\). Its one-step cross-product inequality is \((n-r-i)(n+1-i)\le(n-i)^2\) on the positive range; zeros extend it to all \(i\). Finite covariance against decreasing weights therefore gives a shifted-to-central weighted ratio at least as large as the unweighted one. Vandermonde evaluates that ratio as
\[
\frac{\binom{2n+1-r}{n-r}}{\binom{2n}{n}}
=\frac{n}{n+1}\prod_{j=1}^{r-1}\frac{n-j}{2n-j+1}
\ \ge\ 2\,3^{-r}\quad (1\le 2r\le n,\ r\ge1).
\]
The new weight denominator on the shifted side uses \(n+1\) instead of \(n\). At most \(o(n)\) active factors each lose at most \(1/(n+1)\) of their value. Bernoulli gives at least \(3/4\) retention uniformly in \(i\) for sufficiently large \(n\). The shifted sum is at least \(1+(n-r)(n+1)\). Thus once this exceeds three, passing to \(H-1\) absorbs the rounding while retaining the constant \(3^{-r}\). The unclipped diagonal grows exponentially, and the shifted entries can only increase under clipping. Uniformly for \(1\le r\le n/2\), all sufficiently large \(n\) satisfy
\[
H(n,n)-1\le3^r\bigl(H(n-r,n+1)-1\bigr).
\]

This is an integer-array obstruction to deriving the diagonal Ramsey limit from these named inequalities. It controls every fixed row and the proportional-distance jump test simultaneously. Constructing actual critical graph colorings imposes further conditions. The accompanying source proves finite binomial and covariance implications when its native checker accepts them; the analytic discussion above is a mathematical argument. The exact-integer census checks the first two active harmonic attenuation thresholds and a four-by-four genuine Ramsey seed.
