# Repairing approximate bounded-degree directional rows

Let \(H\) be a square-free edge subgraph of the binary \(n\)-cube, \(n\ge1\). Write \(f_i(x)\) for the indicator of its direction-\(i\) edge at \(x\). Suppose each row has a Boolean predictor \(P_i\) of multilinear degree at most \(d\) over \(\mathbb F_2\). Let \(\delta_i=\Pr_x[P_i(x)\ne f_i(x)]\) under the uniform vertex law and \(\bar\delta=n^{-1}\sum_i\delta_i\). If a predictor uses its own coordinate, fix that coordinate to whichever bit gives the smaller conditional disagreement. Since \(f_i\) omits that bit, the new predictor has error at most \(\delta_i\) and degree at most \(d\). Use the resulting errors below.

Put \(C_0=4\) and \(C_d=2^{4d}\) for \(d\ge1\). There is a square-free graph \(P^*\) with rows of degree at most \(d\) such that
\[
  \frac1n\sum_i \Pr_x[f_i(x)\ne P^*_i(x)]\le C_d\bar\delta.
\]
Consequently, if \(\alpha_d(n)\) is the largest edge density of a square-free \(n\)-cube graph with this degree bound, then
\[
  \rho(H)\le\alpha_d(n)+C_d\bar\delta.
\]
Together with the bounded-degree row theorem, this gives \(\limsup_n\rho(H_n)\le1/2\) for every fixed \(d\) when \(\bar\delta_n\to0\).

**Detecting a predicted square.** For \(d\ge1\), fix distinct axes \(i,j\). On the \(n-2\) outside bits \(y\), write \(P_i=a(y)+x_j b(y)\) with \(\deg a\le d\) and \(\deg b\le d-1\). Both parallel \(i\)-edges are predicted present exactly when \(a(1+b)=1\). This polynomial has multilinear degree at most \(2d-1\), since reducing repeated factors \(y_\ell^2=y_\ell\) cannot increase degree. Multiplying by the corresponding test for the two \(j\)-edges shows that the predicted full-face indicator has degree at most \(4d-2\).

A nonzero multilinear Boolean polynomial of degree at most \(r\) is one on at least a \(2^{-r}\) fraction of inputs. For a nonconstant polynomial choose a variable that occurs and write it as \(A+xB\) with \(B\ne0\) and \(\deg B\le r-1\). Wherever \(B=1\), exactly one choice of \(x\) gives value one. Induct on the degree, starting with the constant one. The argument covers any number of outside bits, including zero.

Thus if this pair has any predicted square, its probability on a uniform rooted face is at least \(2^{-(4d-2)}\). On every predicted square some actual side disagrees. Each of the two rooted indicators for axis \(i\) has disagreement probability \(\delta_i\) after averaging the root over all vertices. The same holds for \(j\). Therefore the predicted square probability is at most \(2\delta_i+2\delta_j\). The translations of the root preserve the uniform measure, so this estimate allows arbitrary dependence among the errors.

**Removing rows.** Keep rows having \(\delta_i<1/C_d\) and set all remaining predictors identically to zero. With \(d\ge1\), two retained rows give a full-face probability strictly below \(4/C_d=2^{-(4d-2)}\), which excludes every predicted square. Rows exactly on the threshold are deleted. For \(d=0\), the predictors are constants. A pair of retained constant-one rows would predict a square with probability one, whereas their combined four-edge error bound is strictly below \(4/C_0=1\). Deleted directions have no edges, so all coordinate pairs are square-free in the repaired graph.

For a retained row, its repaired disagreement is \(\delta_i\le C_d\delta_i\). For a deleted row, its repaired disagreement is at most one, and \(1\le C_d\delta_i\) by deletion. Sum these bounds to obtain the displayed disagreement estimate. The difference in overall edge densities is bounded by the same disagreement average because each undirected cube edge has two endpoints. The density comparison therefore costs a single factor \(C_d\).
