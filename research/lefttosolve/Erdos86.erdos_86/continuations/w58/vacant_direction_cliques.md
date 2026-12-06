# Vacancy on every pair of a large direction set

Consider a square-free subgraph of \(Q_n\). Write \(b_i=2p_i-1\) for the signed edge density in direction \(i\), and \(v_{ij}\) for the vacancy among all \(ij\)-squares. Fix \(\gamma>0\) and let \(A\) be the directions with \(b_i\ge\gamma\). Set \(V_{ii}=1\) and \(V_{ij}=v_{ij}\) off the diagonal.

For every nonnegative set of weights \(w_i\) on \(A\),
\[
              \sum_{i,j}V_{ij}w_iw_j
                    \ \ge\ \gamma^2\Big(\sum_iw_i\Big)^2 .       \tag{1}
\]
Two consequences distinguish positive signed density from positive vacancy alone.

* For each \(0\le\theta<\gamma^2\), join \(i,j\) if \(v_{ij}>\theta\). Every independent set has size at most \(t=\lfloor(1-\theta)/(\gamma^2-\theta)\rfloor\). Thus a positive proportion of high-density axes forces a polynomial-size set of axes on **every pair** of which the vacancy is larger than \(\theta\).
* For every probability law \(\pi\) on \(A\), the complete-graph densities with independently sampled labels satisfy
\[
        \mathbb E_{i_1,\ldots,i_r\sim\pi}
             \prod_{a<b}V_{i_ai_b}\ \ge\ \gamma^{r(r-1)} .        \tag{2}
\]
For distinct directions the geometric reading of this product samples the face position independently for each pair. Formula (2) does not require the ensemble to minimize vacancy, any limit theorem or positive-semidefiniteness of the vacancy matrix.

## Signed-row estimate and large cliques

Let \(X_i(x)\) be \(+1\) on an occupied \(i\)-edge and \(-1\) otherwise. Around the corners of an \(ij\)-face the average of \(X_iX_j\) is \(+1\) on an empty square, \(-1\) on an opposite-two square and zero on the other allowed patterns. With \(o_{ij}\) the opposite-two fraction, Cauchy gives the stronger matrix inequality
\[
       \left(\sum_i w_i b_i\right)^2
       \le \sum_i w_i^2+\sum_{i\ne j}(v_{ij}-o_{ij})w_iw_j .
\]
This holds for real signed weights. To obtain (1), use nonnegative weights supported on \(A\) and drop the subtracted terms. In particular any set of \(s\) high axes has
\(\gamma^2s^2\le s+\sum_{i\ne j}v_{ij}\); if they are independent in the stated graph of pairs this is at most \(s+s(s-1)\theta\). This proves the independence bound.

Write \(M=|A|\). The elementary graph Ramsey bound \(R(t+1,k)\le\binom{t+k-1}{t}\) follows by splitting according to adjacency to one vertex and inducting. Therefore if \(\binom{t+k-1}{t}\le M\), \(A\) contains a \(k\)-set with every \(v_{ij}>\theta\). For fixed \(t\) this gives \(k=\Omega_t(M^{1/t})\). If the whole graph has density at least \(1/2+\varepsilon\), one may take \(\gamma=\varepsilon\); at least \(\varepsilon n/(1-\varepsilon)\) axes satisfy \(b_i\ge\varepsilon\), by averaging the bounded biases. For example \(\theta=\varepsilon^2/2\) gives an exponent at least \(\varepsilon^2/2\). The simultaneous per-pair lower bound is then independent of \(n\). The statement applies to every superhalf graph. A half-dense graph may have positive overall vacancy while its direction graph of positive vacancies is bipartite, as in the balanced quadratic construction.

## Relative clique counting

Let \(T_r\) denote the left side of (2), with \(T_0=T_1=1\). Fix \(r-2\) independently sampled labels \(a_1,\ldots,a_{r-2}\). Write \(C=\prod_{s<t}V_{a_sa_t}\) for their previous clique weight and \(w_i=\pi_i\prod_sV_{a_si}\). Apply (1) to these weights, multiply by \(C\ge0\), and average. Cauchy with weights \(C\) shows
\[
      T_r \ \ge\ \gamma^2\,\frac{T_{r-1}^2}{T_{r-2}}.
\]
The induction starts at \(T_2\ge\gamma^2>0\), so the denominators are positive. The successive ratios \(T_r/T_{r-1}\) are at least \(\gamma^{2(r-1)}\); multiplying gives (2). For a uniform \(A\), sampling directions without replacement lowers the unconditional lower bound by at most \(\binom r2/M\); for a general law the collision cost is at most \(\binom r2\sum_i\pi_i^2\). More precisely the distinct-label contribution alone is at least the right side of (2) minus that collision cost.

There is also a useful strict-threshold count. Put \(\widetilde V_{ij}=(V_{ij}-\theta)_+/(1-\theta)\), including its unit diagonal. Since \(V_{ij}\le\theta+(1-\theta)\widetilde V_{ij}\), condition (1) holds for \(\widetilde V\) with \(\gamma^2\) replaced by \(d=(\gamma^2-\theta)/(1-\theta)>0\). Formula (2) then gives at least \(d^{\binom r2}-\binom r2/M\) for the probability of an ordered distinct \(r\)-tuple of uniformly sampled directions with **all** pair vacancies above \(\theta\). This density bound complements the polynomial-size single set given by the independence argument.

## Common marks

For any prescribed fixed number \(s\) of independently sampled roots, there are also actual axes \(I,J\), disjoint and each of size \(\Omega_{\gamma,\theta,s}(\log M)\), for which every \(ij\)-square rooted at each of these same \(s\) vertices is empty, \(i\in I,j\in J\), while all these cross pairs have \(v_{ij}>\theta\). Indeed the preceding threshold graph has positive density on distinct axes. Conditional on \(v_{ij}>\theta>0\), the chance that a pair stays empty at every one of \(s\) uniform roots equals \(v_{ij}^{s}>\theta^{s}\). Some choice of the same \(s\) roots leaves a graph on \(A\) of density bounded below. They may be taken distinct when \(n\) grows, since the probability of any root collision tends to zero. A positive-density graph contains a balanced complete bipartite graph of logarithmic size. For completeness, duplicate the vertex set into two shores, and sample \(k\) vertices without replacement from the first. The expected number of common neighbors on the second is \(\sum_v\binom{\deg(v)}k/\binom Mk\), at least \(cM(c/2)^k\) when a fraction \(c\) of the vertices have degree at least \(cM\) and \(k\le cM/2\). This exceeds \(k\) for a sufficiently small multiple of \(\log M\). The two resulting sets are disjoint because the original graph has no loops. For \(\theta=0\), first use any fixed threshold strictly between zero and \(\gamma^2\).

These conclusions bound actual direction pairs and marked subconfigurations, not the unrestricted extremal density. Even a positive vacancy on every selected pair refers to its own set of geometric squares. Only the bipartite conclusion uses common roots.

The direct tests use all 2,902 square-free three-cube graphs and 4,627 square-free members of a fixed 16,384-mask four-cube sample. They check 3,247,720 signed weight inequalities and 39,864 relative clique recurrences. The explicit four-cube mask `e7dbe77e` has bias \(1/2\) in all four directions and no vacancies. It attains the independence bound of four at γ = 1/2 and θ = 0.
