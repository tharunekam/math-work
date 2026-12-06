# Varying one colour weight on an ordinary sixteen-vertex maximizer

On every one of the 958 ordinary 335-edge extremizers, the maximum number of admissible directions is exactly 85. For any admissible directions, give one colour weight s and each of the other fifteen weight one. The induced ordered edge density is strictly smaller than 5/9 at every real s>0, and at most 5/9 at s=0. Equality on the boundary occurs by using the cyclic 5,5,6 construction and dropping a colour in its six-part. The catalogue is independently exhausted in the adjacent ordinary335-classes directory.

For the distinguished vertex v let D be its ordinary degree. Let A₀ count directions wholly outside v, let h count directions entering v, and let d count directions leaving v. The colour-word density is

$$
\frac{3\{2(335-D)+A_0+(2D+h)s+d s^2\}}{(15+s)^3}.
$$

For each source vertex, the permitted outgoing set must be independent in its ordinary link. A two-way directed pair is forbidden. Together with ordinary tetrahedron-freeness, these restrictions are sufficient. A bad quadruple on four distinct colours would be an ordinary tetrahedron. Two pairs of repeats would require a two-way pair. A single repeated colour would require it to direct to an ordinary-link edge. Three or more copies of one colour include a forbidden monochromatic triple.

The checker enumerates maximal independent sets in each link. Under a partial set of forbidden arcs, each candidate row is the intersection of a maximal independent set with the permitted targets. All arc coefficients are nonnegative. At v the best row maximizes its cardinality. At any other source a row has weight a or a+s, according to whether it includes v, with a an integer. Two row scores can exchange order only at an integer. Thus the row maximizing the relaxed score at the midpoint maximizes it on the whole closed unit interval. All crossover points lie below 15, so the last interval extends to infinity.

The best independent row in each link gives a cubic upper envelope before mutual directions are resolved. If its gap to 5/9 is strictly positive for positive s in the interval and nonnegative at zero, the entire node is certified. Otherwise a two-way pair of the current row maxima splits the search. One branch forbids the first direction and the other forbids its reverse. The split includes orientations that leave the pair blank. If there is no conflict, the row maximum is a valid template.

The gap after clearing denominators has the form $5s^3+bs^2+cs+d$. The C++ checker compares endpoints and the positive-square-root stationary point using integer arithmetic. For each accepted terminal polynomial, the Python checker independently verifies its sign by Bernstein subdivision with integers. On the infinite interval it substitutes $s=15+y/(1-y)$ and multiplies by $(1-y)^3$. At most two bisections were needed.

For the arc maximum, an independent JavaScript search returns explicit 85-direction orientations for all 958 families. It checks every witness row for opposite arcs and forbidden ordinary link pairs, then exhausts the 86-direction search. The native C orientation filter independently finds 958 and zero feasible inputs at those thresholds.

Run `python3 verify.py`. The receipt records the per-family search digest, terminal polynomial digest, explicit 85-arc witness digest, all exits, checker versions and exact finite scope. The continuum bound concerns a single distinguished weight.
