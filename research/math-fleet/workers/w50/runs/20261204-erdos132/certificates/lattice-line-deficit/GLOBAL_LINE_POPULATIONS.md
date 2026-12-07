# A positive-density line forces rare lengths on a global scale

Let \(A\) consist of \(n\) distinct plane sites, with \(j\ge\delta n\) sites on a line, for fixed \(\delta>0\). Let \(R\) count realized positive lengths with at most \(n\) unordered site pairs. Rotate the marked line to be horizontal, and write \(w_i\) for the population at the \(i\)-th occupied height, in increasing order. Put \(p_i=w_i/n\). There is a constant \(C_\delta\) and an error \(E_\delta(n)=\exp(C_\delta\log(3+n)/\log\log(4+n))\) such that
\[
 R\ \ge\ \left(\frac58+\frac14\sum_i p_i^2\right)n-E_\delta(n).
 \tag{1}
\]
If some horizontal level contains at least half of the sites then \(R\ge n-E_\delta(n)\). Under the additional bound \(D=O(n)\) on total distinct distances, all but \(E_\delta(n)\) lengths in this last case are rare, with the constant also depending on the implied bound. This argument counts the contributions from all occupied heights. It complements the earlier noncollinear lower bound \(\lfloor3j/2\rfloor-E_\delta(n)\), which is stronger when a single level contains almost all sites. [Earlier W50 dense-line result](../../notes/sharp-rare-distances-from-a-dense-line.md)

## Near-disjoint spectra for distinct vertical differences

To prove the bounds for \(R\), it suffices to consider \(R<n\), so \(D\le3n/2\). The earlier W50 dense-line result shows there are \(O_\delta(1)\) occupied horizontal levels and that the palettes \(S_v\) of positive lengths realized at different absolute vertical displacements \(v\) have pairwise intersection at most \(E_\delta(n)\). Its fixed-density proof uses Green–Ruzsa and Chang's theorem. The same conclusion follows from the bounded signed components in the companion paper. Indeed \(|B-B|\le 2D+1\), so the marked horizontal coordinates lie in a bounded-rank progression of width \(O_\delta(n)\). The component argument gives \(g=O_\delta(1)\), hence \(O_\delta(1)\) horizontal parts, each an arbitrary translate of a polynomial-width box on the same steps. Adjoin the finitely many translation constants to the steps to put every horizontal coordinate in one bounded-rank polynomial-width box. If a length occurs at displacements \(v\ne v'\), signed horizontal differences \(x,y\) satisfy \((x-y)(x+y)=(v')^2-v^2\ne0\). The product determines the common length from its two factor values, which are in bounded-rank polynomial-width progressions. Chang's estimate bounds the number of common lengths. Removing all labels occurring at more than one vertical displacement thus costs at most \(E_\delta(n)\) both in the count of labels and in the sum of the palette cardinalities, after enlarging the constant. [Companion factorization and component argument](BOUNDED_RANK_MARKS.md) · [Chang, Proposition 3, Remark 1 and §3](https://math.ucr.edu/~mcc/paper/110%20Factor.pdf)

## The sum of palette sizes is at least \(n-1\)

Adjoin zero to the horizontal palette only. For each positive integer \(t\), let \(Y_t\) consist of all heights of population at least \(t\). If it is nonempty, it gives at least \(|Y_t|\) different nonnegative height differences, by subtracting its least element. Each such positive difference \(v\) comes from two rows each of size at least \(t\). Their signed horizontal difference set has at least \(2t-1\) values: walk monotonically from the difference of the largest first coordinate and smallest second coordinate to the opposite extremes, changing one coordinate at a time. Each length identifies at most two signed differences, so \(|S_v|\ge t\). At displacement zero, distances from the leftmost point in a row of size \(t\), including the zero value, also give \(t\) different lengths. Summing over \(t\) gives
\[
         1+\sum_{v\ge0}|S_v|\ \ge\ \sum_{t=1}^{\max w_i}|Y_t|
            =\sum_i w_i=n.
\]
Thus the union of the palettes has at least \(n-1-E_\delta(n)\) positive values.

## At least one eighth of all ordered-square area supplies safe edges

Call an absolute vertical gap safe if no individual length has more than \(n\) edges at that gap alone. The horizontal gap is safe because a site can have at most two horizontal neighbors at a given length. For \(v>0\), write \(p(y)=w_i/n\) at each occupied height and zero at every unoccupied height, and let \(t(v)=\sum_y\min(p(y),p(y+v))\). At a fixed length there are at most \(2nt(v)\) pairs at vertical gap \(v\), by orienting each pair upwards. A half-open interval of length \(v\) whose mass reaches \(1/2\) implies \(t(v)\le1/2\). Indeed the probability measures \(p(y)\) and \(p(y+v)\) differ on a half-line by precisely this interval mass, and their total variation distance equals \(1-t(v)\). Both choices of half-open endpoints follow by using a strict or a weak half-line.

Partition the rank interval \([0,1]\) into consecutive blocks \(I_i=[l_i,r_i]\) of lengths \(p_i\), disregarding endpoints of zero area. If \(i<k\) and the corresponding vertical gap is unsafe, the mass of each of the two natural half-open intervals between their physical heights is below \(1/2\), hence
\[
                      l_k-l_i<1/2,\qquad r_k-r_i<1/2.
\]
If \(\max_i p_i\ge1/2\), any positive gap admits a half-open interval of its length containing that heavy site. Every gap is safe, and every isolated palette value is rare. This proves the heavy-case assertion, and it implies (1) there since \(\sum_i p_i^2\le1\).

Now \(\max_i p_i<1/2\). The part of \([0,1]^2\) above the diagonal satisfying \(y-x\ge1/2\) is a triangle of area \(1/8\). No same-block square contributes positive area to this triangle. Within an unsafe rectangle \(I_i\times I_k\), its contribution is exactly \(\lambda_{ik}^2/2\), where \(\lambda_{ik}=\max(0,r_k-1/2-l_i)\). In fact \(I_i\cap(I_k-1/2)=[l_i,r_k-1/2]\) if the intersection has positive length. The applicable interval lies in \([0,1/2]\). Such overlap intervals have mutually disjoint interiors, because the two families \(I_i\) and \(I_k-1/2\) are each partitions by intervals. Their translates by \(1/2\), contained in \([1/2,1]\), are likewise disjoint. Both copies lie inside actual rank blocks. For any block, the sum of squares of lengths of disjoint subintervals is at most the square of the block length. Therefore
\[
                 2\sum_{i<k,\ \mathrm{unsafe}}\lambda_{ik}^2
                     \le \sum_i p_i^2 .
\]
The unsafe rectangles cover at most \(\sum p_i^2/4\) of the rank triangle. Each safe unequal-height rectangle has area exactly its count of physical pairs divided by \(n^2\). Horizontal pairs give a further \((\sum p_i^2-1/n)/2\) after division by \(n^2\). Thus the safe gaps account for at least
\[
                        \left(\frac18+\frac14\sum_i p_i^2\right)n^2-\frac n2
\]
unordered site pairs. The remaining pairs number at most \((3/8-\sum p_i^2/4)n^2\).

## Discrete proof by shifting ranks

An alternative avoids areas and gives a finite statement with at most one additional unit of error after conversion to \(R\). Number the sites from \(0\) to \(n-1\) by height, keeping equal heights in contiguous integer intervals \([L_i,U_i)\). Put \(d=\lceil n/2\rceil\). If no row contains at least half the sites, every pair of ranks \(x<y\) with \(x+d<y\) is nonhorizontal. There are \(\binom{n-d}{2}\) such pairs, by shifting the second coordinate down by \(d\).

For an unsafe pair of this kind, the two half-open interval tests give \(L_y<L_x+d\) and \(U_y<U_x+d\), writing the boundaries of the block that contains the given rank. Hence \(x<y-d<U_x\), and \(L_y\le x+d<y\). The two compressed pairs \((x,y-d)\), \((x+d,y)\) are both horizontal. Each assignment is injective. Their images are disjoint because the former lie entirely below \(d\), and the latter entirely at or above \(d\). Thus the number of unsafe far pairs is at most half of all horizontal pairs. Together the horizontal edges and the safe far pairs give
\[
  \#\{\text{safe site pairs}\}\ \ge\
  \binom{n-d}{2}+\tfrac12\sum_i\binom{w_i}{2}.
\]
The source module VerticalFarCompression.lean states the exact finite compression, its two disjoint copies, the far-pair count and the resulting safe budget.

## Converting the pair budget to rare values

Every frequent length that occurs in just one palette uses at least \(n+1\) pairs at an unsafe gap. The number of such lengths is at most \((3/8-\sum p_i^2/4)n\). All lengths occurring across two or more palettes cost at most \(E_\delta(n)\). Subtract this bound from the \(n-1-E_\delta(n)\) positive lengths above, absorbing constants in the error, to get (1). The arithmetic and the area argument involve all heights, including those of points outside the initially marked set.

For a comparison family, use \(m\) equally spaced horizontal coordinates on each of \(k\) levels separated by \(2^{1/4}\). A distance is indexed by a distinct pair of absolute coordinate differences \((a,b)\), since its square is \(a^2+\sqrt2\,b^2\). For \(a,b>0\) it has exactly \(2(m-a)(k-b)\) unordered realizations. Axis differences have weights \((m-a)k\) or \(m(k-b)\). At fixed \(k\), letting \(m\to\infty\) yields
\[
 \lim R/(km)=\frac1k\left(1+\sum_{b=1}^{k-1}\min\{1,k/[2(k-b)]\}\right).
\]
As \(k\to\infty\), these constants tend to \((1+\log 2)/2\). Thus a universal conclusion \(R\ge(c-o_\delta(1))n\) for all fixed positive line densities can have \(c\) at most \((1+\log2)/2\).
