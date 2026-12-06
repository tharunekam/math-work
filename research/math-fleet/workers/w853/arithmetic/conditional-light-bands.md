# Conditional lower bounds from occurrences of changed bands

Put \(D_{ij}=|i-j|\), extend a permutation \(f\) of the positive bands by \(f(0)=0\), and write \(P_f=\operatorname{per}(f(D)), P_0=\operatorname{per}(D)\). Give each derangement \(\sigma\) weight \(w_0=\prod_iD_{i,\sigma(i)}\). This note gives two exact lower tests for \(P_f>P_0\).

## A transposition

Swap \(d<e\), let \(N_j\) count edges of band \(j\), set \(a=e/d\) and \(T=N_d+N_e\). The ratio of the two derangement weights is \(a^{2N_d-T}\). Partition the derangements by
\[
          (T,\ {\bf1}_{N_d>0},\ {\bf1}_{N_e>0}).
\]
For a nonempty class let \(S=\sum w_0\), \(M=\sum w_0N_d\), \(l=\lfloor M/S\rfloor\), and \(r=M-lS\). Its new mass is at least
\[
              (S-r)a^{2l-T}+r a^{2(l+1)-T}.
\]
Indeed, the piecewise affine interpolation of \(i\mapsto a^{2i-T}\) at all integers is convex. Evaluation at \(M/S\) gives the best possible bound from those two moments on integer support. The sum of the class bounds is \(J\). The expression equals the exact new mass if either band is absent, and whenever \(T\le3\): when both are present and \(T\le3\), the possible \(N_d\) lie at two consecutive integers.

For comparison the same bound can use only \(T\). At orders \(11,\ldots,17\) there are 258 pairs \(d<e,\ d+e<n\). Conditioning only on \(T\) proves 124 of their inequalities. Recording the two presence indicators proves all 258. This range lies outside the previously proved reflection condition \(d+e\ge n\).

## A bound for every band permutation

Put \(G(X,Y)=\operatorname{per}(D+X\Delta_++Y\Delta_-)\), with \(\Delta_+=(f(D)-D)_+\) and \(\Delta_-=(D-f(D))_+\) entrywise. Write \(c_{r,s}=[X^rY^s]G\). For \(K\ge0\) and odd \(J'\ge1\),
\[
           P_f\ \ge\ \sum_{r=0}^K\sum_{s=0}^{J'}(-1)^s c_{r,s}.
\]
In each derangement, normalize factors by their positive original weights. The positive perturbations give a product \(\prod(1+p_i)\); truncating its elementary-symmetric expansion after order \(K\) gives a nonnegative lower bound. Multiply by the exact nonnegative product of the decreasing factors \(\prod(1-q_i)\), where \(0\le q_i<1\). The odd Bonferroni bound gives a lower estimate for this last product (apply inclusion-exclusion to independent events of probabilities \(q_i\)). Multiplying by the nonnegative truncated first product, and summing, proves the formula. Each \(c_{r,s}\) uses only minors of the natural matrix with at most \(r+s\) rows and columns removed, by fixing a partial matching of changed edges.

At \((K,J')=(3,3)\) this proves all the same 258 transpositions. At \((3,5)\) it proves all 119 nonidentity permutations of the lowest five bands at each \(11\le n\le14\), and all 23 nonidentity permutations of the lowest four bands at each \(15\le n\le17\). The accompanying program computes the finite comparisons directly by an integer subset expansion. Calling it without parameters emits the accompanying receipt. The transposition numerator is scaled by \(d^ne^n\), which clears all denominators. Numerical positivity over these ranges leaves other finite orders open.

## Error on a growing low block

Suppose all changed bands have index at most \(h<n/8\), and let \(T\) be the number of occurrences of changed bands. Write \(\mathbb P_f\) for the derangement measure normalized by \(P_f\). Any nonnegative lower test exact on \(T\le3\) loses at most \(P_f\,\mathbb P_f(T\ge4)\); this applies to the transposition test above. For a general block an example is simply the sum of the exact masses of the strata with \(T\le3\), retaining their full counts and discarding the rest.

For \(n\ge32\), a codimension-one permanent inside any submatrix obtained by deleting at most three rows and three columns is at most \(256/n^2\) times the permanent of that submatrix. Indeed, starting with a matching missing row \(i\) and column \(j\), choose a matched row \(u\) with both \(|u-j|\) and \(|i-\sigma(u)|\) at least \(n/8\). Among at least \(n-4\) matched rows, the two short-distance exclusions disqualify at most \(n/2+2\); thus at least \(n/4\) rows work. Replace \(u\to\sigma(u)\) by \(u\to j,\ i\to\sigma(u)\). These new weights equal the unchanged natural distances, and relative to the removed weight the gain is at least \(n/64\). The output identifies \(u\) as the preimage of \(j\). This proves the bound, including when the shorter matching set is empty.

If \(s\) bands change, there are at most \(2sn\) changed cells and each has new weight at most \(h\). Summing over unordered choices of four compatible changed edges and using the preceding ratio four times yields
\[
 \mathbb P_f(T\ge4)\ \le\ \frac1{4!}\left(\frac{512sh}{n}\right)^4.
\]
In the already established asymptotic comparison (eventual-strict-minimization.md), the final uniform estimate before contradiction applies to every family with \(2\le L=\sum_d(f(d)-d)^2=O(n)\): the analytic tube and endpoint estimates require only this upper bound. It gives \(\log(P_f/P_0)\ge cL/n^2\) for an absolute \(c>0\) and all sufficiently large \(n\) on such a family. Hence a lower test exact on \(T\le3\) itself proves strict positivity eventually whenever \((sh)^4=o(Ln^2)\) in this range. For transpositions this includes \(e=o(\sqrt n)\), uniformly in the gap, and more generally \(e^4=o((e-d)^2 n^2)\) under \(L=O(n)\). For arbitrary permutations of the first \(h=o(n^{1/4})\) bands use \(s\le h,\ L\le h^3=o(n),\ L\ge2\). This asymptotic statement uses the previous analytic gap. It provides neither a numerical starting order nor an independent resolution of the all-orders problem.
