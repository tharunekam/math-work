# Subcube-cover complexity of the retained edges

For each direction \(i\) in a set \(S\) of \(m\) directions, cover its retained sites by conjunctions of coordinate literals. Each conjunction describes a subcube of the site's Boolean coordinates. Let \(T\) be the total number of terms in these disjunctive normal forms, counting terms from different rows separately. If the square-free graph has average degree \(s=\sum_{i\in S}p_i>0\) in those directions, then
\[
                T\ \ge\ s\,2^{(s-1)/2}.
\]
Thus a fixed positive edge density in arbitrarily many directions requires an exponential number of terms. A square-free graph with polynomially many terms across all \(n\) rows has density \(O(\log n/n)\). The construction in *subcube_rows.md* has just \(n\) terms and achieves that order. The inequality below permits errors in either direction.

## Charging at a vertex

Let \(f_i\) be the true row, and let \(g_i\) be its proposed union of conjunctions. Choose one satisfied term for each row with \(f_i(x)=g_i(x)=1\), using any fixed tie rule. Let \(D(x)\) count these rows. Each of their unordered pairs \(i,j\) has a missing opposite edge. If the opposite \(i\)-edge is missing, either the term chosen in row \(i\) requires coordinate \(j\), or that term still holds after flipping \(j\). In the latter case the \(i\)-th approximation has a false positive at \(x+e_j\). The same holds with \(i,j\) exchanged. Each witness consisting of a row and one of its required coordinates can pay only for their one unordered pair. A false-positive witness at \(x+e_j\) in row \(i\) can likewise be used only for that pair at \(x\).

Let \(s=\sum_i\Pr(f_i=g_i=1)\) and \(F=\sum_i\Pr(g_i=1,f_i=0)\), with all probabilities at uniform vertices. Averaging the preceding count gives
\[
 \frac{s(s-1)}2\le \mathbb E\binom D2
 \le \sum_t w_t k_t+(m-1)F.
\]
Here \(w_t\) is the probability that term \(t\) is chosen in its own row, and \(k_t\) is its width. A false-positive rate in row \(i\) can be counted once for each \(j\in S\setminus\{i\}\); uniform measure is invariant under that flip. Use consistent terms without repeated literals, discarding impossible terms. Each selected term holds on a subcube of probability \(2^{-k_t}\), so \(w_t\le 2^{-k_t}\). Coordinates required outside \(S\) cause no problem because using the full width only increases the upper bound.

For \(s>0\), the positive numbers \(w_t/s\) sum to one. Their base-two entropy is at most \(\log_2 T\), so
\[
 \sum_t w_t k_t\le \sum_{w_t>0} w_t\log_2(1/w_t)
              \le s\log_2(T/s).
\]
Combining gives the error-tolerant certificate inequality
\[
 \boxed{\ \frac{s(s-1)}2\le s\log_2(T/s)+(m-1)F.\ }
\]
An exact representation has \(F=0\) and \(s\) equals the true average degree. In particular, in cubes with positive limiting density, approximations with \(\log T=o(m)\) and \(F=o(m)\) capture only \(o(m)\) total row density. To see this, if \(s/m\) stays bounded below on a subsequence, the left side is of order \(m^2\), whereas both right-hand terms are \(o(m^2)\).

The replay checks every vertex of every square-free three-cube, using both exact and approximate covers. It checks the entropy bound in the equivalent integer form \(2^{\sum_t c_t k_t}(\sum_t c_t)^{\sum_t c_t}\le(2^nT)^{\sum_t c_t}\), where \(c_t=2^n w_t\) counts selections. Run `python3 -B certificate_entropy.py`. The finite checks use 2,902 graphs and 5,804 cover comparisons.
