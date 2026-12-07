# Exact marked-sum loss in bounded characteristic

Let \(h\ge2\) and let \(B,C\) be disjoint nonempty color classes in an ordinary integer \(B_h\) set. Write \(b=|B|, c=|C|\). For any labeling \(f\) in an abelian group put \(B'=\{(x,f(x)):x\in B\}\), define \(C'\) likewise, and write
\[
 S=B'+(h-1)C',\qquad M=|2B'+(h-1)C'|,\qquad K=M/|S|.
\]
One has \(|S|=b\binom{c+h-2}{h-1}\) by true physical \(B_h\)-uniqueness. Suppose the marking group has exponent dividing an integer \(e\ge1\). Put \(L=\max_y|\{s\in S:\operatorname{mark}(s)=y\}|\). Then
\[
       K^{he}\ \ge\ \binom{b+h-1}{h}/L.
\]
This bound holds on every such finite input, regardless of the physical diameter or any prefix price.

Indeed take a nonempty \(X\subseteq S\) of minimal growth under addition by \(B'\). Petridis' minimal-growth inequality gives \(|X+rB'|\le K^r|X|\) for all \(r\ge1\). The *pointwise dilation* \(e\cdot(hB')\) has \(\binom{b+h-1}{h}\) distinct physical positions because multiplication by \(e\) is injective on the integers and \(B_h\) identifies all true \(h\)-sums. Its marks are all zero. There are at least \(|X|/L\) different marks among \(X\). Choose one representative per mark and translate this dilation by each representative. The translates are disjoint and all lie in \(X+(he)B'\), proving the inequality. The same statement applies after any exponent-\(e\) quotient of the marking group, with the resulting lower estimate still valid for the original mixed cardinality. For the minimal-growth inequality see [G. Petridis, *New proofs of Plünnecke-type estimates for product sets in groups*](https://arxiv.org/abs/1101.3507).

For comparable \(b,c\asymp n\), an injection on \(B\) has \(L\le\binom{c+h-2}{h-1}\) by fixing the old \((h-1)\)-multiset. It follows that \(M\gg_h n^{h+1/(he)}\), with comparisons uniform in \(e\). For \(h=3\), binary XOR labels therefore cost \(\gg n^{19/6}\) distinct joint physical and marked mixed four-sum labels. This already applies on isolated finite critical donors. If the image on both color classes is itself an injectively corresponding \(B_h\) set in the marking group, then \(L=1\) and \(M\gg_h n^{h+1/e}\). If \(h=3\) and the projected parameter pair marks are Sidon, one has \(L\le b\) by fixing the \(B\)-site and decoding the two remaining \(C\)-sites. This last case includes a parabola chart over a field of odd characteristic, giving \(\gg n^{3+2/(3e)}\) for its joint marking.

The mechanism that rules out arbitrary growing characteristic in ArbitraryFieldMarkedExpansion.md uses the full collection of physical prefix deadlines. The bounded-characteristic estimate here needs just the original ordinary \(B_h\) property and injectivity of the indicated marks.
