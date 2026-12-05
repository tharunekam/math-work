# Local tests for bounded-degree rows

Let a graph on the binary cube have row indicators \(f_i\) independent of
their own coordinate. Choose a set \(S\) of at least \(k\) directions and
write \(\rho_S=|S|^{-1}\sum_{i\in S}\mathbb E f_i\). In each of the
following experiments all fixed bits are independent fair bits.

* Let \(\sigma_S\) be the probability that a uniformly chosen unordered
  pair of directions in \(S\), with all other bits fixed, gives a square
  with all four edges present.
* Choose \(i\) uniformly from \(S\) and \(J\) uniformly from the
  \((d+1)\)-subsets of \(S\setminus\{i\}\). Freeze the bits outside
  \(\{i\}\cup J\). Let \(\tau_{d,S}\) be the probability that the sum in
  \(\mathbb F_2\) of the \(2^{d+1}\) row-\(i\) indicators on this
  \(J\)-face is one.

Let \(u_d(k)\) be the largest edge density of a square-free graph on
\(Q_k\) all of whose rows have Boolean multilinear degree at most \(d\).
The bounded-degree row theorem gives
\(\limsup_{k\to\infty}u_d(k)\le 1/2\) for fixed \(d\).
For \(k\ge d+2\), put
\[
 A_k=\binom{k}{2}2^{k-2},\qquad
 B_{k,d}=k\binom{k-1}{d+1}2^{k-d-2}.
\]
Then
\[
 \rho_S\le u_d(k)+(1-u_d(k))
       \min\{1,A_k\sigma_S+B_{k,d}\tau_{d,S}\}.                 \tag{1}
\]

To prove this, choose \(K\) uniformly from the \(k\)-subsets of \(S\)
and freeze all bits outside \(K\). The expected density of the resulting
cube is \(\rho_S\). Its \(A_k\) square tests have expected total failure
count \(A_k\sigma_S\). Its \(k\) rows each have \(\binom{k-1}{d+1}\)
choices of transverse directions and \(2^{k-d-2}\) choices of the other
bits. By uniform sampling the mean total number of failed parity tests
is \(B_{k,d}\tau_{d,S}\). These equalities follow by choosing a uniform
test within the sampled cube and then forgetting the cube. A union
bound controls the chance that any test fails.

When all parity tests in the cube pass, each restricted row has degree
at most \(d\). Indeed, its derivative in a \((d+1)\)-set \(J\) has
multilinear coefficients \(c_{J\cup T}\) indexed by subsets \(T\)
disjoint from \(J\), if \(c_U\) are the coefficients of the row.
The tests say that this derivative is the zero function. Uniqueness
of multilinear representation kills each of these coefficients. Every
monomial of degree greater than \(d\) contains some such \(J\).
Consequently the density on a cube passing both tests is at most
\(u_d(k)\). The upper bound one on every other cube gives (1).

**Supersaturation.** Fix \(0<\varepsilon<1/2\). Choose
\(k=k(d,\varepsilon)\ge d+2\) with
\(u_d(k)\le1/2+\varepsilon/2\). Whenever \(|S|\ge k\) and
\(\rho_S\ge1/2+\varepsilon\), (1) yields
\[
 A_k\sigma_S+B_{k,d}\tau_{d,S}
 \ \ge\ \frac{\rho_S-u_d(k)}{1-u_d(k)}
 \ \ge\ \frac{\varepsilon}{1-\varepsilon}.
\]
Thus in square-free graphs an excess in many specified directions
forces a positive failure rate for the directional parity test on
those directions. In graphs with degree at most \(d\) on all selected
rows it forces a positive density of filled squares on pairs from \(S\).
Taking \(S\) to be all directions also gives the asymptotic half bound
when both local failure probabilities tend to zero.

**Approximation by explicit rows.** For each \(i\in S\), choose a
polynomial \(q_i\) of degree at most \(d\), omitting \(x_i\). Write
\(e_S=|S|^{-1}\sum_{i\in S}\Pr[f_i(x)\ne q_i(x)]\). An alternative
bound is
\[
 \rho_S\le u_d(k)+(1-u_d(k))
       \min\{1,A_k\sigma_S+k2^{k-1}e_S\}.                       \tag{2}
\]
The induced cube has \(k2^{k-1}\) edges, with expected total discrepancy
count \(k2^{k-1}e_S\). If all sampled edges agree with their given
models, each restricted row has degree at most \(d\). The same argument
as for (1) applies. In particular, for a square-free graph, a fixed
sufficiently small mean approximation error bounds the mean density
on \(S\) by \(1/2+\varepsilon\), uniformly in the ambient dimension.

The directional parity statistic can be small even for a row far from
every global polynomial of degree at most \(d\). On \(N\ge d+1\)
variables take \(f(x)=x_1\cdots x_{d+1}\). Its parity test fails with
probability \(1/\binom N{d+1}\), while its distance to the nearest
degree-\(d\) polynomial is \(2^{-(d+1)}\). For every assignment of the
remaining bits, the parity on the first \(d+1\) bits forces at least
one discrepancy, and the zero polynomial attains that distance.
