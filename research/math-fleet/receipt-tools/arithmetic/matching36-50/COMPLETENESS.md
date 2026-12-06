# Independent matching-collision bound for orders 36 through 50

## Arithmetic statement

For positive integers \(e,b\), write \(e=bq+r\) with \(0\le r<b\), and define

\[
\phi(e,b)=b\binom q2+rq.
\]

Fix an order \(N\), a label count \(t\) with \(2t\le N\), and a finite list of triples \((b_i,c_i,e_i)\) of positive integers. Assume

\[
e_i\le t,\qquad e_i\le b_i c_i,
\]
\[
\sum_i(b_i+c_i)\le N-2t,
\qquad
\sum_i\bigl(\phi(e_i,b_i)+\phi(e_i,c_i)\bigr)\le \binom t2.
\]

The exact maximum of \(\sum_i e_i\) in this arithmetic model, after optimizing over \(t\), is given below.

| \(N\) | Maximum cells | One maximizing \(t\) | Used endpoints | Collision cost |
| --- | --- | --- | --- | --- |
| 36 | 22 | 8 | 20 | 28 |
| 38 | 24 | 9 | 20 | 36 |
| 40 | 27 | 11 | 18 | 54 |
| 42 | 28 | 11 | 20 | 52 |
| 44 | 30 | 11 | 22 | 54 |
| 46 | 33 | 12 | 22 | 66 |
| 48 | 35 | 13 | 22 | 78 |
| 50 | 37 | 13 | 24 | 78 |

For \(t=0\), positive layers are impossible and the empty list gives zero. The report includes every per-label maximum, including \(t=0\). There are 180 vector entries and 172 profiles for positive \(t\).

## Why the collision cost has this form

If \(e\) incidences are distributed among \(b\) endpoints with degrees \(d_1,\ldots,d_b\), their repeated unordered pairs number \(\sum_j\binom{d_j}{2}\).

Whenever two degrees satisfy \(d_a\ge d_b+2\), moving one incidence from the larger degree to the smaller reduces this sum by \(d_a-d_b-1>0\). Repeating this operation reaches a balanced degree list with \(r\) degrees \(q+1\) and \(b-r\) degrees \(q\). Its pair count is

\[
(b-r)\binom q2+r\binom{q+1}2
=b\binom q2+rq=\phi(e,b).
\]

Thus \(\phi(e,b)\) is a lower bound for the row-endpoint collision count, and \(\phi(e,c)\) gives the corresponding column-endpoint bound. The displayed global collision inequality is the hypothesis used by the arithmetic calculation.

## Completeness of the dynamic program

For a fixed label count \(t\), let

\[
\gamma_t(h,e)
=
\min_{\substack{b+c=h\\b,c\ge1\\e\le bc}}
\bigl(\phi(e,b)+\phi(e,c)\bigr),
\]

with \(1\le e\le t\). The implementation enumerates every such endpoint split. Symmetry in \(b,c\) permits \(b\le c\).

Let \(D_t(h,z)\) be the minimum total collision cost among finite lists having exactly \(h\) endpoints and \(z\) cells. The empty list gives \(D_t(0,0)=0\). All other initial states are infinite. The recurrence is

\[
D_t(h,z)
=
\min_{\substack{2\le a\le h\\1\le e\le\min(t,z,\lfloor a^2/4\rfloor)}}
\left(D_t(h-a,z-e)+\gamma_t(a,e)\right).
\]

A list contributing to the left side has a last layer. Removing that layer gives a state and a layer considered on the right side. Replacing its endpoint split by one attaining \(\gamma_t(a,e)\) preserves its endpoint and cell totals while weakly decreasing its collision cost.

Conversely, a finite state on the right side comes from a previously constructed list and a concrete endpoint split retained with the minimizing layer cost. Appending that split gives an admissible list with the asserted totals. Induction on \(h\) proves that the recurrence computes the exact minimum.

Each transition uses at least two endpoints and at most \(t\) cells. Hence a profile within an endpoint allowance \(H\) has at most \(\lfloor H/2\rfloor\) layers and at most \(t\lfloor H/2\rfloor\) cells. These bounds make the enumerated state space exhaustive.

All collision costs are nonnegative. The implementation can therefore replace every value exceeding \(\binom t2\) by the sentinel \(\binom t2+1\), and discard any layer already exceeding that budget. Any extension of such a state also exceeds the budget.

For each \(N,t\), the answer is the greatest \(z\) for which some \(h\le N-2t\) satisfies \(D_t(h,z)\le\binom t2\). The program computes the table up to \(H=50-2t\) once and reads the smaller endpoint allowances from the same table. Every predecessor has a smaller endpoint total, so this reuse preserves the recurrence for all eight orders.

## Independent arithmetic replay

The implementation uses endpoint total and cell cardinality as its state indices and minimizes collision cost. It performs 449,091 feasible transitions.

A separate replay checks all 172 reconstructed profiles and their 690 layers. It recomputes each layer's collision cost using the integer-sum identity

\[
\phi(e,b)=\sum_{j=0}^{e-1}\left\lfloor\frac jb\right\rfloor,
\]

then checks positivity, \(e\le t\), \(e\le bc\), the endpoint budget, the collision budget, and the claimed cell total.

The full computational body completed in a JavaScript V8 runtime. Native Node and native Lean checks remain pending. All arithmetic used here is on small exact integers.

## Reproduction and provenance

Run the standalone source with

    node independent-matching.mjs > replay.json

The output should equal the report's result object. The report binds the source by byte count, SHA256, and Git blob ID.

The generic label, endpoint, and collision-budget model comes from matching32.mjs in tharunekam/math-work at commit 52c50ce9bed9f04f3e00e3cc8b64bab7adc1f7c5. The independent audit reproduces all corrected reference vectors. The \(N=50\) vector has 26 entries for \(t=0,\ldots,25\), including the second consecutive value 33 at \(t=10\).

These are exact maxima for the stated arithmetic model. Geometric realization and the larger finite certificate packets retain their own verification records.
