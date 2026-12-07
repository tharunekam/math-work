# What a minimum local set actually looks like in a dense five-cycle blow-up

Let \(G\) be a subgraph of a balanced complete five-cycle blow-up, with positive vertex weights summing to one and class masses \(1/5\). Let \(2/5<q<3/5\), put \(\alpha=\min(5q-2,3-5q)>0\), and suppose each vertex is missing at most \(\alpha^2/10000\) of its allowed neighbour mass. Then **every minimizing physical mass-\(q\) selector** takes two whole nonadjacent classes \(i,k\), no mass in two classes, and the remaining \(q-2/5\) in the unique selected partial class \(j\) adjacent to \(i\) alone. In \(j\) one can choose the vertices of lowest degree into \(i\) until the target is reached, splitting a mass at the cutoff. Consequently
\[
    \beta_q(G)=\min_{i\to j}\int_0^{q-2/5} d_{j\to i}^{\uparrow}(s)\,ds ,
\]
where \(d_{j\to i}^{\uparrow}\) is the increasing quantile of the actual degree into \(i\) on class \(j\), parameterized by its own physical mass in \([0,1/5]\). The minimum is over the ten directed compatible edges. Ties in degree allow arbitrary selection at the cutoff. The proof also works for measurable kernels inside a complete balanced five-cycle; the quantile selectors themselves attain the infimum.

In particular if each compatible pair is biregular (the degrees are constant in each direction), and \(M_{ij}\) is its missing unordered mass, the exact answer is
\[
          \beta_q=L(q)-(5q-2)\max_{i\sim j}M_{ij}.
\]
Equal missing mass in the five pairs achieves the [sharp total missing-mass bound](Exact-five-cycle-envelopes.md) even for structured defects. For an ordinary balanced blow-up with \(p\) vertices per part one may, for example, remove the same number of disjoint perfect matchings on each successive pair. Taking \(p\) sufficiently large and the removed proportion sufficiently small gives exact finite examples throughout any prescribed compact subinterval of \((2/5,3/5)\).

## Confining a minimizing selector to one of the ten patterns

Write \(\rho=\alpha^2/10000\). Consider a minimizing selector and let \(y_i\in[0,1]\) be the fraction selected from class \(i\); thus \(\sum y_i=5q\). Against the *complete* balanced template its cost is \(\sum y_i y_{i+1}/25\). Its actual minimum cost is at most \(L(q)\) by using a complete-template selector. Total missing mass is at most \(\rho/2\) by the degree assumption. It follows that
\[
      P(y)=\sum y_i y_{i+1}-\sum y_i+2\le25\rho/2 .
\]
For a random subset \(S\) of the five labels, choosing each independently with probability \(y_i\), this polynomial is \(\mathbb E[e(C_5[S])-|S|+2]\). Its integrand is a nonnegative integer; deleting an endpoint of each induced edge leaves at most two independent labels. Zero is possible only for an independent pair or for three labels inducing precisely one edge. In particular the integrand is at least one whenever \(|S|\notin\{2,3\}\).

Set \(\eta=\alpha/16\). We have \(P(y)<\eta^2\). If two coordinates belong to \([\eta,1-\eta]\), then conditioned on the other three bits the two outcomes where both are zero or both are one have cardinalities differing by two. At least one cardinality is outside \(\{2,3\}\), with conditional probability at least \(\eta^2\). This contradiction proves there is at most one intermediate coordinate. If there were none, \(\sum y_i\) would lie within \(5\eta<\alpha\) of an integer, also impossible. Write \(j\) for the sole intermediate coordinate. The other four are within \(\eta\) of zero or one. Exactly two are near one, and \(|y_j-(5q-2)|\le4\eta\), since \(5q\in[2+\alpha,3-\alpha]\).

Call the two almost full labels \(I\). Both \(I\) and \(I\cup\{j\}\) have probability at least \((1-\eta)^4(\alpha-4\eta)>\eta^2\) in the independent-label experiment. Each therefore has zero integrand. This says precisely that the two almost full labels are nonadjacent and \(j\) sees exactly one of them.

## Enforcing the exact support by degree comparison

In the ideal selector on these labels, the marginal selected-neighbour degrees of the two full classes are \(0\) and \((5q-2)/5\). The partial class has marginal \(1/5\); the two empty classes have marginals \((1+5q-2)/5\) and \(2/5\). The strict gaps on either side of \(1/5\) are at least \(\alpha/5\). For the actual selector, every marginal in any one class differs from its ideal value by at most \(8\eta/5+\rho\): the two neighbouring class fractions have changed by at most \(4\eta\) each, and the graph is missing at most \(\rho\) at its vertex. Using this conservative bound twice would cost \(16\eta/5+2\rho\). In fact at most one of the two neighbours is the intermediate coordinate, so the sharper error is \(5\eta/5+\rho=\eta+\rho\). Hence \(2(\eta+\rho)<\alpha/5\). Every vertex in an almost full class strictly undercuts every vertex in \(j\) in marginal cost, whereas every vertex in an almost empty class costs strictly more.

At a minimum, moving positive selected mass from a larger marginal cost to available capacity of smaller marginal cost is impossible. For a pair of finite vertices the linear term is strictly negative and the quadratic term nonpositive. Thus, since class \(j\) is partially occupied, the two almost full classes are completely full and both almost empty ones are empty. In the measurable case transfer sufficiently small positive masses between subsets separated by the uniform strict margin. The first-order term is negative and the quadratic error is bounded by a constant times the square of the transferred mass. An optimizing density exists by weak-star compactness of \(0\le f\le1,\int f=q\) and rectangle approximation of the bounded kernel in \(L^1\). Only the chosen compatible pair can now contribute edges. Sorting by the degree into its full endpoint gives exactly the displayed quantile formula.

For the perfect-matching examples every compatible pair has constant missing degree in both directions. More generally its constant remaining degree is \(1/5-5M_{ij}\), because each class has mass \(1/5\). Multiplying by \(q-2/5\) and minimizing proves the stated biregular formula. For example with \(n=5p\) and one perfect matching removed per pair, \(M_{ij}=1/(25p)\) and each actual vertex is missing \(2/(5p)\) of its full degree; the hypotheses hold whenever \(p\ge4000/\alpha^2\). The resulting graph is the categorical product \(C_5\times K_p\).
