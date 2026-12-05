# Finite circuit and threshold complexity forced by a cube density surplus

For a Boolean function \(f\), write \(I_j(f)=\Pr[f(x)\ne f(x+e_j)]\) for its influence under uniform bits. Let \(f_i\) be the direction indicators of an arbitrary square-free cube subgraph and \(p_i=\mathbb E f_i\). Each \(f_i\) omits its own bit.

**Pair inequality.** For distinct \(i,j\),
\[
 p_i+p_j-1\le \tfrac12\bigl(I_j(f_i)+I_i(f_j)\bigr).
\]
Indeed the probability that both parallel \(i\)-edges of a uniform \(ij\)-square are present is \(p_i-I_j(f_i)/2\), by invariance under the transverse flip. The analogous event for the \(j\)-edges is disjoint from it. For any set \(T\) of \(t\ge2\) axes, summing the inequalities gives
\[
 \frac1t\sum_{i\in T}(p_i-\tfrac12)
 \ \le\ \frac{1}{2t(t-1)}
     \sum_{i\in T}\ \sum_{j\in T\setminus\{i\}} I_j(f_i). \tag{1}
\]
Any Boolean functions \(g_i\) may replace \(f_i\) on the right upon adding \(t^{-1}\sum_{i\in T}\Pr[f_i\ne g_i]\). This follows by testing discrepancies at both endpoints of a \(j\)-edge. The approximants may have fully occupied squares. Conditioning on the bits outside the \(t-1\) tested directions makes the restricted influence sum their ordinary average sensitivity on \(t-1\) bits. This gives the following consequences.

## Alternation on increasing chains

Suppose that for each considered row, after coordinate reversals of its choosing, it changes at most \(a_i\) times along every maximal increasing chain of the cube. The same condition holds on a face, because an increasing chain there extends to a maximal increasing chain of the original cube. More generally, the argument only needs the condition on the selected faces.

Put \(m=t-1\). If \(C_j\) is the number of changing edges between levels \(j\) and \(j+1\) on one such face, the expected number of changes on a uniform maximal chain is \(\sum_j C_j/[(m-j)\binom mj]\le a_i\). It follows that the restricted total influence is at most
\[
 \frac{\sum_j C_j}{2^{m-1}}
 \ \le\ a_i\,m\,2^{1-m}\binom{m-1}{\lfloor(m-1)/2\rfloor}.
\]
The exact bound for any integer \(a_i\) is the sum of the \(\min(a_i,m)\) largest numbers \((m-j)\binom mj\), divided by \(2^{m-1}\). Indeed every ratio \(C_j/[(m-j)\binom mj]\) lies in \([0,1]\) and the ratios sum to at most \(a_i\). The linear maximum assigns one to the largest layer cuts. A symmetric Boolean function that toggles on exactly those rank boundaries attains the bound. For \(a_i=1\) this is a majority threshold. Substituting in (1) bounds the mean row surplus on \(T\) by
\[
 \left(\frac1t\sum_{i\in T}a_i\right)
   2^{-m}\binom{m-1}{\lfloor(m-1)/2\rfloor}.
\]
In particular unate rows, including arbitrary affine halfspaces, have \(a_i=1\). Graphs whose rows are all unate have edge density at most \(1/2+(1+o(1))/\sqrt{2\pi(n-1)}\). A uniform mean alternation of \(o(\sqrt n)\) also suffices for the half-density bound. These estimates allow an added mean row approximation error as in (1).

## De Morgan formulas and bounded-depth circuits

A De Morgan formula with \(\ell\) leaves gives a row \(f\) of mean \(p\) total influence at most \(2\sqrt{p(1-p)\ell}\le\sqrt\ell\). For completeness, let \(A=f^{-1}(0), B=f^{-1}(1)\). The formula partitions \(A\times B\) into at most \(\ell\) rectangles whose terminal literal distinguishes the two inputs. At an AND choose a false child using only the input in \(A\), and at an OR choose a true child using only the input in \(B\), breaking ties deterministically. Negations have been moved onto the leaves. Within a terminal rectangle \(U\times V\), Hamming-neighbor pairs can differ only in that literal's coordinate and form a matching, of size at most \(\sqrt{|U||V|}\). Sum over rectangles and apply Cauchy–Schwarz. The number of changing unoriented edges is at most \(\sqrt{\ell|A||B|}\), giving the stated influence estimate. Constant functions have zero influence. This is Khrapchenko's formula lower bound. [Lecture notes with the rectangle formulation](https://www.math.utoronto.ca/rossman/2429-L2.pdf)

If row \(i\) is represented by such a formula of leaf size \(\ell_i\), freezing bits only decreases its required size. In particular
\[
 p(G)-\tfrac12\le\frac{\sum_i\sqrt{\ell_i}}{2n(n-1)}.
\]
A graph of surplus \(\delta>0\) therefore needs mean De Morgan leaf size at least \(4\delta^2(n-1)^2\). If \(t\) rows each exceed \(1/2+\varepsilon\), their mean square-root size exceeds \(2\varepsilon(t-1)\). These conclusions allow unbounded input repetition. The separate bounded-read theorem permits XOR and all other binary gates at arbitrary depth.

For a fixed depth \(d\ge2\), Boppana's theorem bounds the total influence of an unbounded-fan-in AND/OR circuit with \(s\) gates and input negations by \(C_d(\log(2+s))^{d-1}\). Therefore circuits of size \(\exp(o(n^{1/(d-1)}))\) for all rows force the half-density bound. Applied to the \(j\) least costly members of any collection of high rows, (1) gives \(s_{(j)}\ge \exp(c_d[\varepsilon(j-1)]^{1/(d-1)})-2\), where \(s_{(j)}\) is the \(j\)-th smallest size. [Boppana, *The average sensitivity of bounded-depth circuits*, 1997](https://doi.org/10.1016/S0020-0190(97)00131-2)

## Real polynomial threshold degree

Suppose \(g_i\) is the sign of a real polynomial of degree \(d_i\), with a fixed convention at zero, expressed as a Boolean row. Real threshold degree is different from the degree of the exact Boolean polynomial over \(\mathbb F_2\). Restriction to \(m\) free bits preserves this representation with degree at most \(\min(d_i,m)\). Kane's average sensitivity bound already gives \(o(m)\) total influence at each fixed degree. Consequently, among rows of any fixed real threshold degree, at most boundedly many can exceed \(1/2+\varepsilon\). [Kane, *The Correct Exponent for the Gotsman–Linial Conjecture*, Theorem 2](https://arxiv.org/abs/1210.1283)

Using the bound \(8d\sqrt m\) stated in Theorem 1 of the September 2026 preprint below yields the explicit finite inequality
\[
 \frac1t\sum_{i\in T}(p_i-\tfrac12)
 \ \le\ \frac1t\sum_{i\in T}\Pr[f_i\ne g_i]
          +\frac{4}{\sqrt{t-1}}\frac1t\sum_{i\in T}d_i. \tag{2}
\]
A constant threshold contributes zero influence. For exact threshold rows of degree at most \(d\), the number with \(p_i>1/2+\varepsilon\) is at most \(1+16d^2/\varepsilon^2\). In arbitrary graphs, an approximation with mean error \(a<\delta=p(G)-1/2\) requires mean real threshold degree at least \((\delta-a)\sqrt{n-1}/4\). The finite constant and the growing-degree conclusion in (2) use the cited preprint. [*Average sensitivity of polynomial threshold functions*, Theorem 1, September 25, 2026](https://github.com/openai/math/tree/main/preprints/Average-Sensitivity-of-Polynomial-Threshold-Functions-September-25-2026)

Run `node chain_influence.js` and compare with *chain_influence.json*. The replay checks every square-free graph through dimension three, perturbations of the direction indicators, and every Boolean truth table through four variables under all coordinate reversals. It also checks attainment of the exact rank-layer bound for each admissible alternation count.
