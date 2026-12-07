# A sharp local-density interval on both sides of a half

For a finite triangle-free graph of minimum degree at least a third of its order, use positive vertex weights summing to one and the corresponding weighted degree hypothesis. Write \(\beta_q\) for the least unordered edge mass of any physical subweight of mass \(q\). For every
\[
        |q-1/2|\le 1/6250000,\qquad
        \beta_q\le L(q)=\frac{5q-2}{25}.
\]
The balanced complete five-cycle blow-up attains this value throughout the interval. It is the only extremal weighted graph up to splitting twin vertices. The discrete conclusion gives \(\lfloor qn\rfloor\) vertices with at most \(L(q)n^2\) edges. Balanced blow-ups realize equality whenever the required class selections are integral.

The line \(L(q)\) is the conjectured local-density function of Erdős, Faudree, Rousseau and Schelp on a wider range of \(q\). The assertion here is confined to the displayed interval and closed degree hypothesis. [Bedenknecht, Mota, Reiher and Schacht, Introduction](https://www.math.uni-hamburg.de/home/schacht/2019/Andrasfai.pdf).

## Transporting the half estimate

Set \(c=1/50000000\). We first show that any graph in this class whose true half minimum is at most \(1/50-c\) satisfies the strict upper bound \(\beta_q<L(q)-c/26\) throughout the stated interval. Put \(\beta_{1/2}=1/50-\theta\). If \(q=1/2-d\) with \(0\le d\le8c\), scale a minimizing half by \(1-2d\). The gap between \(L(q)\) and the resulting cost is at least
\[
        c(1-2d)^2-3d/25-2d^2/25>c/26 .
\]
For \(q=1/2+d\), take a minimizing half \(x\), write \(y=w-x\), and use \(x+2d y\). Its cost equals \(\beta_{1/2}+2d\,e(x,y)+4d^2e(y)\), with the bilinear cross term satisfying \(e(x,y)=\sum x_v\deg(v)-2\beta_{1/2}\). Here \(e(y)\le1/8\). If \(\beta_{1/2}>0\), the independence ratio is less than \(1/2\), and the [independence inequality](Five-cycle-stability.md) implies \(\alpha\le2/5+7\theta\). This follows immediately by expanding \(\alpha(1/2-\alpha)/2\) above \(\alpha=2/5\); below \(2/5\) it is automatic. Every degree is at most \(\alpha\), so \(e(x,y)\le4/25+11\theta/2\). Thus the gap is at least
\[
        c(1-11d)-3d/25-d^2/2>c/26 .
\]
Both scalar comparisons follow by inserting \(d=8c\). For \(\beta_{1/2}=0\), use \(e(x,y)\le1/4\) instead, giving a cost at most \(d/2+d^2/2<L(q)-c/26\).

## The five-cycle selectors at mass \(q\)

It remains to consider a graph whose half minimum exceeds \(1/50-c\). By the [closed-degree inverse theorem](Closed-one-third.md) it lies in a complete five-cycle blow-up with weights \(w_i\) within \(20c\) of \(1/5\). For each directed cycle edge \(i\to j\), take all of part \(i\), all of the unique class \(k\) nonadjacent to both endpoints, and a fraction \((q-w_i-w_k)/w_j\) of part \(j\). Each fraction lies strictly between zero and one throughout the stated range.

On the complete blow-up the sum of the ten costs is
\[
    2q-1+w^\mathsf{T}(A-I)w
       = 2q-4/5+z^\mathsf{T}(A-I)z,\qquad z=w-\mathbf1/5 ,
\]
where \(A\) is the five-cycle adjacency. Its largest eigenvalue on the zero-sum space is \(2\cos(2\pi/5)<1\), so the average cost is at most \(L(q)\), strictly less if \(z\ne0\). Any missing cross-edge strictly reduces the average, since the selection on its oriented pair has strictly positive partial fraction. Equal class weights and all allowed edges are necessary for equality. In that complete balanced example, transfer concavity permits a minimizer with two full sites and \(q-2/5\) on another for \(2/5\le q\le3/5\). Two nonadjacent full parts and a third adjacent to exactly one give energy \(L(q)\). An adjacent full pair costs at least \(1/25\), and a third part sees at least one of two nonadjacent full parts. This proves attainment.

More generally, \(\beta_q\ge L(q)-c/26\) already recovers a five-cycle map and a proper five-cycle maximal completion. For such a graph if \(\beta_q\ge L(q)-e\), the ten-cost identity gives \((1-2\cos(2\pi/5))\sum_i(w_i-1/5)^2\le10e\). It also bounds the total missing allowed edge mass by \(5e/\lambda_{\min}\), where \(\lambda_{\min}=\min_{i\to j}(q-w_i-w_k)/w_j>0\). These inequalities concern the actual classes of each completion. [Exact fraction checks](verify_local_density_interval.py) · [Replay](local-density-interval-replay.json).
