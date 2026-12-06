# Displacements of coloured \(B_h\) sums and independently chosen rank intervals

Let \(A\) be \(B_h\) in an abelian group. Take \(k+s=h+1\) disjoint colours, with nonempty finite sets \(B_1,\ldots,B_k,H_1,\ldots,H_s\) in the corresponding classes. Each tuple below uses exactly one site in every designated colour. Fix nonempty \(P\subset B_1+\cdots+B_k\) and put \(Q=H_1+\cdots+H_s\), \(p=|P|\), \(q=\prod |H_j|\). Assume \(k,s\ge1\). Set \(r=\max(0,2s-h)\), and let \(M\) be the product of the \(r\) smallest sizes among the high sets (an empty product equals one). Then
\[
 |\,(u+Q)\cap(v+Q)\,|\le M\quad(u\ne v\in P),\qquad
 |P+Q|\ge\frac{pq^2}{q+(p-1)M}.
\]

Indeed both the old \(k\)-tuples and the high \(s\)-tuples are recovered from their sum by \(B_h\); if needed one pads equal shorter sums with the same vertex on each side. Consider a representation of \(v-u\) as \(\sum x_j-\sum y_j\) in the high colours. Every \(x_j\ne y_j\), since cancelling a shared vertex in \(u+\sum x_j=v+\sum y_j\) would leave equal \(h\)-term sums. Their old multisets would have to agree, contrary to \(u\ne v\).

In two such representations, fix the \(x_j\) in any \(r\) designated positions. Moving the negative terms across and cancelling the fixed positive coordinates yields an equality of \(2s-r\le h\) terms. Thus its two multisets coincide. For a designated colour the remaining negative coordinates agree separately. For an undesignated colour its multisets are \(\{x_j,y'_j\}=\{x'_j,y_j\}\); since \(x_j\ne y_j\), this forces coordinatewise equality. The chosen \(r\) coordinates determine the whole representation. Choosing the smallest high classes gives \(M\). Finally apply Cauchy to the multiplicities of the \(p\) translates of \(Q\). This includes the four-colour integer result in *TwoOldRankFourSumExpansion.md*. For nonnegative weights on the old labels the identical Gram matrix bound gives
\[
 \big\|\sum_{u\in P} w_u{\bf1}_{u+Q}\big\|_2^2
 \ \le\ (q-M)\sum w_u^2+M(\sum w_u)^2 .
\]
For complex weights the right-hand side with their absolute values is valid.

For an integer \(B_h\) prefix with \(n\) vertices and \(a_n\le Dn^h\), choose \(s=\lceil h/2\rceil\), \(k=\lfloor h/2\rfloor+1\). Give the enumeration \(h+1\) cyclic colours. Use each high class on ranks \([n/2,n]\), so \(q\asymp_h n^s,\ M\asymp_h n^{2s-h}\). For the \(k\) old colours choose independently geometric rank bins \([2^j,2^{j+1})\), restricting all \(j\) to \(\alpha\log_2 n\le j\le\beta\log_2 n-1\), where \((k-1)/k<\alpha<\beta<1\). Every old box has \(p\gg_h n^{k\alpha}\gg n^{k-1}=n^{h-s}\). Thus every box attains \(\gg_h n^h\) distinct physical labels in an interval of length at most \((h+1)Dn^h+1\). There are \(\asymp_{h,\alpha,\beta}(\log n)^k\) boxes. Hence a positive fraction (depending on the fixed parameters) of all possible labels carry representations for a positive fraction of those boxes, simultaneously. At one label any two different representations are disjoint by cancelling a shared site and applying \(B_h\).

The same argument with each of \(k\) full old classes partitioned into blocks of size between \(n^{1-1/k}\) and \(2n^{1-1/k}\) gives \(\asymp n\) possible box signatures and \(\gg n\) signatures at a positive fraction of labels. This applies to arbitrary partitions of these sizes. It holds on every critical prefix, whether the set has many such prefixes or few.

A single integer-valued score can record all the geometric bins on their selected ranges. On colour \(i\le k\) use \(\lfloor\log_2(\operatorname{rank} a)\rfloor^i\), and put zero on the high colours. One can fix \(\alpha,\beta\) as above sufficiently close together that
\(d\alpha^{d-1}>\beta^{d-1}-\alpha^{d-1}\) for \(2\le d\le k\). Compare two old bin vectors at their last differing index \(d\). Writing \(T=\log_2 n\), the difference in their \(d\)th powers has size at least \(d(\alpha T)^{d-1}\). Variation in all the smaller powers together is at most \((\beta^{d-1}-\alpha^{d-1})T^{d-1}+O_h(T^{d-2})\) for \(d\ge2\), and there are no smaller powers for \(d=1\). The scores distinguish all the chosen boxes at large \(n\). Therefore their physical sum and scalar score together attain \(\Theta(n^h(\log n)^k)\) distinct labels, with constants depending on \(h,D,\alpha,\beta\). This is an exact finite consequence of integer sum uniqueness. It imposes no contradiction on Erdős 41.
