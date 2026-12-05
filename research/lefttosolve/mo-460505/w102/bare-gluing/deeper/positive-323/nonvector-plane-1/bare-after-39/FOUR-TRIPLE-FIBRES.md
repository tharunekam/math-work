# Four three-point fibres distinguish the two graphs

Let \(G_k=\{(x,x^k):x\in\mathbf F_{27}\}\) for \(k=2,4\). In both, the nonzero omitted differences are precisely the vertical subspace without its origin. Thus an affine isomorphism of the graphs preserves the family of linear three-dimensional complements to the vertical subspace. A complement has the form \(y=L(x)\) with \(L\) ternary-linear. Its parallel cosets intersect \(G_k\) in the fibres of \(x^k-L(x)\). Existence of a complement with exactly four three-point fibres is an affine invariant.

Over \(\mathbf F_{27}\), every ternary-linear map is uniquely of the form \(a x+b x^3+c x^9\). Indeed two different coefficient triples give different functions since their difference is a nonzero polynomial of degree at most nine, and the two spaces both have \(27^3\) elements. Translating the input and output preserves the fibre-size multiset. For the square graph this removes the linear \(x\) term. For the quartic graph the identity \((x+t)^4=x^4+t x^3+t^3x+t^4\) lets us remove the \(x^3\) term. The remaining functions have the form
\[
 x^2+a x^3+b x^9,\qquad x^4+a x+b x^9.
\]
Scaling input by \(u\) and output by \(u^{-k}\) scales the first coefficient by \(u^{3-2}\) or \(u^{1-4}\). Both powers permute the 26-element multiplicative group. If the coefficient is nonzero, set it to one, leaving 27 possible values of \(b\). If it vanishes, normalize the remaining coefficient to zero or one because \(\gcd(9-k,26)=1\). This leaves 29 cases for each graph.

In the field with \(\alpha^3=\alpha+1\), encode coordinates \(a+b\alpha+c\alpha^2\) as \(a+3b+9c\). For \(x^2+x^3\) the four three-point fibres are \(\{11,12,15\},\{4,10,24\},\{3,14,21\},\{5,17,19\}\). In the quartic class the triply occupied fibre counts in parameter order \((0,0),(0,1),(1,0),\ldots,(1,26)\) are
\[
0,3,\ 0,1,0,1,1,1,3,3,3,3,3,2,2,3,3,2,3,3,0,1,1,1,1,0,1,1,0.
\]
Therefore the graphs are affinely inequivalent. This check addresses the even-dimension uniqueness question using only the two graphs, without requiring classification of all other point sets.

The full section census also checks every one of the 33,880 three-space directions in the 729-point affine space. Exactly 702 directions for the square graph and zero for the quartic graph have parallel classes consisting of nine empty, thirteen singly occupied, one doubly occupied and four triply occupied cosets. The two graphs have identical parallel-section profile distributions for dimensions two and four. [All section data](maximum-sidon-affine-section-profiles.json) · [replay](count-maximum-sidon-section-profiles.mjs). The two numeric section claims also have a separate core Lean source under the W102 global-cap directory.
