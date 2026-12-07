# Explicit prices for five equal B vertices

This gives a second proof of FIVE_EQUAL_SIDE.md. The earlier replay used 185 intervals and 5,920 row tests. The explicit price formula below reduces the test to nine cubic or quartic Bernstein charts with 44 coefficients in total.

Write \(w\in(0,1]\) for the common normalized B weight, \(\mu=3(1-5w)_+^2\), and recall that row-pattern feasibility is
\[
 w\sum_{i\in E}q_i\le 3(1-(5-|E|)w)_+^2+2w^2J(E)-\mu .
\tag{1}
\]
When \(w\le1/5\) use \(d=5,\ H=6(1-5w)+3w\). Otherwise choose \(d\in\{2,3,4,5\}\) with \(1/d\le w\le1/(d-1)\). At an endpoint either applicable choice works, and \(w=1\) uses \(d=2\). Put \(r=1-(d-1)w\in[0,w]\). Use \(H=3r^2/w\) if \(d=5\), and \(H=\min(2w,3r^2/w)\) if \(d<5\). In each case define
\[
 q_i =
 \begin{cases}2w(d-1-i)+H,&0\le i<d,\\ 0,&d\le i\le4.\end{cases}
\]

## All row patterns

Since \(J(E)=\sum_{i\in E}(4-i)-\binom{|E|}{2}\), rewrite (1) using \(q_i-2w(4-i)\). Put \(p=5-d\). On the first \(d\) indices the difference is the single constant \(H-2wp\). On the last \(p\) indices the differences run from \(-2w(p-1)\) to zero; when \(p>0\), all are at least \(H-2wp\). Thus for fixed cardinality the largest possible sum is obtained by taking the tail indices first, in reverse order.

For \(|E|\le p\), the maximum is \(-w|E|(|E|-1)\) and (1) follows since residual squares with more flags are no smaller. Otherwise let \(|E|=p+h,\ h\ge1\). Cancelling tail contributions reduces (1) to
\[
 whH\le3\big[(1-(d-h)w)_+^2-(1-5w)_+^2\big]-w^2h(h-1).
\]
For \(w\le1/5\) the difference after inserting \(H=6(1-5w)+3w\) is \(2h(h-1)w^2\ge0\). For \(w\ge1/5\) use \(H\le3r^2/w\). The case \(h=1\) is immediate. For \(h\ge2\) the surplus over \(3hr^2\) is
\[
(h-1)\big[3r(2w-r)+(2h-3)w^2\big]\ge0.
\]
This proves (1) for every row.

## Positive objective

Let \(G=\mu+w\sum_{i=0}^4(q_i-q_i^2/12)-1\). In the small-weight branch test \(P=12G\). In all other branches test \(P=12wG\). On each \(d<5\) interval test both possible values \(H=2w,\ 3r^2/w\); one of them gives the selected prices at every point. There are eight distinct polynomials. The polynomial for \(d=5,\ H=3r^2/w\) uses a midpoint split at \(9/40\); all other branches require no split. The exact coefficients and interval endpoints are supplied in five-price-polynomials.json. The independent verifier checks each Bernstein identity against the original price expression at the required distinct rational interpolation points. The polynomial degree is at most four. All 44 coefficients are strictly positive, proving \(G>0\) on the positive-weight domain. At \(w=0\) the limiting small-weight polynomial is positive as well.

FivePricePolynomials.lean states the explicit real polynomial inequalities and the two algebraic row surpluses. The earlier exact integer verifier independently establishes the dual on its separate 185-chart partition. This proof covers arbitrary weights and numbers of A rows. The hypotheses are five equal B weights and an ABB-only hitting subfamily.
