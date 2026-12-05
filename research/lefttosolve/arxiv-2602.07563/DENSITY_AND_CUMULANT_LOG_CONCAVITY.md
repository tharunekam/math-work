# Two distinct log-concavity questions about the random matching cost

Johan Wästlund asks in §2.4 whether the log-concavity visible in the density on the three-by-three board holds more generally. In §4.2, following Conjecture 10, he separately suggests that the sequence of coefficients of the cumulant generating function may be log-concave. The first property holds on every feasible board. The second fails already on the two-by-two and three-by-three boards. [Source paper](https://arxiv.org/html/2602.07563v1#S2.SS4) · [Cumulant discussion](https://arxiv.org/html/2602.07563v1#S4.SS2)

## Density

Suppose the entries have a joint log-concave Lebesgue density invariant under permutations of the rows and columns. This includes iid rate-one exponential entries. For every \(1\le k\le\min(m,n)\), the minimum cost of a size-\(k\) matching admits a log-concave Lebesgue density.

For a fixed matching \(M\), write \(L_M(w)=\sum_{e\in M}w_e\). The region \(K_M=\{w:L_M(w)\le L_{M'}(w)\ \forall M'\}\) is an intersection of linear half-spaces. Distinct matchings tie in a finite union of proper hyperplanes of measure zero. Symmetry permutes these regions transitively, so all have the same positive probability and give the same conditional law of the optimal cost. On \(K_M\) this cost equals the nonzero linear functional \(L_M\). Its conditional density is the pushforward under \(L_M\) of the joint density multiplied by \(\mathbf 1_{K_M}/\Pr(K_M)\), which is log-concave. In linear coordinates with first coordinate \(L_M\), this pushforward density is a marginal, so Prékopa's theorem proves the assertion. The same argument applies to any finite transitive family of distinct nonzero linear costs under a symmetry group of the input law. [Prékopa's theorem, reviewed by Saumard and Wellner, Theorem 3.3](https://doi.org/10.1214/14-SS107) · [Earlier conditional-cone argument for this matching model](ALL_RECTANGLE_OPTIMAL_CONE_VARIANCE_TUBE.md)

## Cumulant coefficients

On a two-by-two board the two perfect matchings use disjoint pairs of iid exponentials, so their costs are independent \(\mathrm{Gamma}(2,1)\) variables. Their minimum \(C\) has survival function \(e^{-2t}(1+t)^2\) for \(t\ge0\). For \(Y=2C\), integrating its density gives
\[
 F(u)=\mathbb E e^{uY}=\frac{1-u/2}{(1-u)^3}.
\]
Therefore the coefficient of \(u^p\) in \(\log F(u)\) equals \(a_p=(3-2^{-p})/p\), for every \(p\ge1\). In particular \(a_1=5/2,\ a_2=11/8,\ a_3=23/24\), and \(a_1a_3-a_2^2=97/192>0\). Rescaling \(Y\) to \(C\) multiplies each coefficient by \(2^{-p}\) and preserves this strict failure of log-concavity. The accompanying Lean source uses the registered physical integral directly for the two-by-two board.

The coefficients printed in §2.4 of the source yield a second direct check: on the original scale for the three-by-three board the first three are \(49/36,\ 73/288,\ 8185/139968\); the difference between the product of the neighbors and the square of the middle term is exactly 309313/20155392. This addresses the unnumbered coefficient observation. The positivity of the cumulants in Conjecture 10 and the full zero-free disk in Conjecture 11 are separate questions.
