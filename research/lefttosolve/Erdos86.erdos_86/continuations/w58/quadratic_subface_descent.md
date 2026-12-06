# Sharp tradeoff between retained dimension and vacancy for quadratic rows

Let \(H_n\subseteq Q_n\) be square-free, with each directional presence indicator a multilinear polynomial of degree at most two over \(\mathbb F_2\), and suppose its edge density tends to \(1/2\). For every fixed \(0<\theta\le1\) there is an actual coordinate face \(F_n\) of dimension \(\lfloor\theta n\rfloor\) with
\[
 p(F_n)\to\tfrac12,\qquad
 v(F_n)\le \frac{(2\theta-1)_+}{\theta^2}\,v(H_n)+o(1).               \tag{1}
\]
In particular one can keep half the coordinates and make the vacancy tend to zero. The coefficient in (1) is sharp as a uniform bound over this class, even if the outside assignment is chosen after selecting the coordinates. The existing half-density theorem for quadratic rows by itself gives no such guarantee for the faces of an individual graph.

## Two sets of directions

Write \(p_i\) for the mean of row \(f_i\) and \(V_{ij}\) for the \(ij\)-square vacancy. We use two statements from [the quadratic vacancy bound](quadratic_vacancy_bound.md). First, the number of directions having \(p_i>1/2+\epsilon\) is bounded independently of dimension for fixed \(\epsilon>0\), so \(\mathbb E_i|p_i-1/2|\to0\). Discard \(o(n)\) exceptional axes to obtain uniform closeness. Second, for a square-free cube and a family of nearly balanced directions having at most a fixed number of distinct unit translates per row, the average \(V_{ij}\) within that family tends to zero as its size grows. Directions outside the family are unrestricted.

For a quadratic Boolean polynomial of polar rank \(r\), there are at most \(2^{r+1}\) translates. Its sign has correlation at most \(2^{-r/2}\) with any affine sign, by averaging a first difference over two uniform inputs. In every pair, square-freeness and cancellation across the two axis bits give
\[
 4V_{ij}=2-2p_i-2p_j+
  \mathbb E(-1)^{f_i+\partial_i f_j}+
  \mathbb E(-1)^{f_j+\partial_j f_i}.
\]
Thus two good rows of rank at least \(R\) have \(V_{ij}\le\max_{k\ {\rm good}}|p_k-1/2|+2^{-R/2}/2\). For each fixed \(R\), the degree-normalized total vacancy within the good rows of rank below \(R\) tends to zero by the bounded-translates statement (if this set stays small its normalized contribution is already negligible). Choose \(R_n\to\infty\) slowly enough to preserve that conclusion. The good axes of rank at least \(R_n\) then also have negligible internal vacancy. Put the discarded \(o(n)\) axes in either set. We have partitioned all axes into \(A,B\) with
\[
 \sum_{\{i,j\}\subseteq A}V_{ij}+
 \sum_{\{i,j\}\subseteq B}V_{ij}=o(n^2).                              \tag{2}
\]

Take \(A\) to be the larger set, write \(a=|A|/n\ge1/2\), and put \(k=\lfloor\theta n\rfloor\). If \(|A|\ge k\), choose a uniform \(k\)-subset of \(A\). Its expected pair vacancy tends to zero by (2). If \(|A|<k\), keep the entire set \(A\) and a uniform \((k-|A|)\)-subset of \(B\). Each cross pair survives with probability \((k-|A|)/(n-|A|)\). Consequently its expected pair vacancy is at most
\[
 \frac{n(n-1)}{k(k-1)}\frac{k-|A|}{n-|A|}\,v(H_n)+o(1).
\]
At fixed \(k<n\), the middle ratio decreases as \(|A|\) increases. Substituting \(n/2\) gives (1), including odd \(n\) by rounding. For \(k=n\) the statement is immediate.

Fix the remaining bits uniformly. This preserves the expected pair vacancy. The expected edge density tends to \(1/2\), as every chosen set has \(\Theta(n)\) axes and the original mean absolute directional bias vanishes. Every restriction remains quadratic and square-free. In growing dimensions the supremum of densities in this class is at most \(1/2+o(1)\) by the finite high-row theorem. Thus the realized densities converge to \(1/2\) in mean absolute deviation. Condition on densities at least \(1/2-o(1)\) using a sufficiently slowly decreasing tolerance and take an outcome of vacancy no greater than the conditional mean.

## Sharpness under arbitrary coordinate restrictions

Use the [paired quadratic construction](quadratic_vacancy_equality.md) in \(n=4t\) dimensions. There are two sets \(X,Y\) of \(2t\) directions. Pair the directions in \(X\), write \(u_h\) for the parity of pair \(h\), and assign \(b_i=0,1\) to its two members. Define
\[
 Q=\sum_{h<k}u_hu_k+\sum_{i\in X}b_i x_i,\qquad
 f_i=\partial_iQ\quad(i\in X),\qquad
 f_j=Q+\sum_{k\in Y\setminus\{j\}}x_k\quad(j\in Y).
\]
All global row means are \(1/2\). Two directions of \(X\) either have complementary rows on one pair or flip across each other. Two directions of \(Y\) flip across each other. Thus there are no vacancies within either set. On a mixed \(i,j\) square the \(i\)-edges agree. If they are present then the \(j\)-edges differ, since \(\partial_i f_j=f_i\), proving square-freeness. If they are absent, the \(j\)-edges agree.

These facts persist with arbitrary outside bits fixed. On a restriction retaining \(x\ge3\) axes of \(X\) and \(y\ge2\) of \(Y\), every chosen \(i\)-row varies with an \(X\) bit outside its own pair, hence is balanced. Each chosen \(j\)-row is balanced from another free \(Y\) bit. When the \(i\)-row is absent, the remaining free \(Y\)-bit makes the common \(j\)-bit absent with probability \(1/2\). Thus the unconditional vacancy of each mixed directional pair is \(1/4\). The vacancy on the restriction is \(xy/[2k(k-1)]\), \(k=x+y\), while the whole cube has \(v(H_n)=n/[8(n-1)]\).

For \(k/n\to\theta>1/2\), both \(x,y\ge k-n/2\) grow. The product \(xy\) is minimized by using all \(n/2\) coordinates of one set. Therefore every such face has vacancy at least \(v(H_n)(n-1)(2k-n)/[k(k-1)]\), and equality is attained. At \(\theta\le1/2\) a one-set restriction has zero vacancy and, in growing dimension, can be chosen balanced. This proves sharpness of the entire uniform tradeoff.

The unrestricted argument in [Marked vacancy descent](marked_vacancy_descent.md) applies to all square-free graphs but uses a measured fluctuation and can produce much smaller face dimensions. The linear dimension guarantee here uses the degree-two row hypothesis.
