# Short signed relations among integer row gaps and sharp odd-order packing

Let \(A\) be an ordinary \(B_h\) row of integers. Give an arbitrary graph on distinct vertices of \(A\) an orientation, and give its edge \(e=u\to v\) the scalar label \(\ell(e)=v-u\). If a finitely supported integer vector \(c\) on edges satisfies \(\sum |c_e|\le h\) and \(\sum c_e\ell(e)=0\), its integer divergence vanishes at every vertex. Indeed, reverse the edges with negative coefficients and repeat each edge according to its absolute multiplicity. The equality says that the sum of all heads equals the sum of all tails. Their lengths agree and are at most \(h\), so padding with any existing vertex makes the \(B_h\) property applicable and proves equality of the multisets. Conversely, zero divergence always gives zero scalar sum.

On the complete graph this short-circulation criterion is equivalent to ordinary \(B_h\). For an equality of two \(h\)-sums, pair the summands in any order across the two sides, discard pairs of identical sites, and orient the other edges from the first side to the second. The corresponding signed multiplicities have total absolute value at most \(h\) and zero total scalar label. The divergence is the difference of the original vertex multisets (already after cancellation), so the short-circulation criterion makes these multisets equal.

In a forest a finitely supported circulation must vanish identically: any nonempty finite edge support has a leaf, at which its unique incident nonzero coefficient would give nonzero divergence. Therefore the edge labels of every oriented forest on an ordinary \(B_h\) row are \(h\)-independent: for lists of edges \(u,v\) with combined length at most \(h\), equality of their label sums identifies the lists up to permutation. This works for unequal list lengths and for non-disjoint edges. Multiplying or dividing all labels by the same nonzero factor preserves the implication. The integral statement keeps the prescribed edge labels, so in particular it forbids coincidences whenever \(h\ge2\).

## Residue loss and a factor of two at odd orders

In each nonempty residue fibre of a finite \(A\) modulo \(M\), take the star from its smallest vertex to every other vertex. The normalized positive edge gaps lie in \([1,L]\), \(L=\lfloor\mathrm{diam}(A)/M\rfloor\), and give an \(h\)-independent set \(D\) of size
\[
                     k=|A|-|A\bmod M| .
\]
One can instead use the chain of consecutive members of each fibre for a bound using its largest consecutive gap. The verified module *DisjointQuotientGaps.lean* covers the star argument directly: the upper endpoint recovers the edge identity and every lower endpoint is discarded by the partial inverse. Shared star centers are allowed.

Let \(h=2b+1\ge3\), \(D\ne\varnothing\), \(m=\min D\), and \(P=bD\) the set of sums of exactly \(b\) members with repetitions. Then \(|P|=\binom{k+b-1}{b}\). The two sets \(P\) and \(m+P\) are disjoint, since an equality would involve lists of sizes \(b\) and \(b+1\) with combined length \(h\). Both lie in \([bm,bL+m]\). Thus
\[
           2\binom{k+b-1}{b}\le bL-(b-1)m+1.
\]
For \(h=3\) this yields \(2k\le L+1\); the cut argument strengthens it to the full squared-fibre bound in *SharpDoubleFibreSpectra.md*. For \(h=5\) one obtains \(k(k+1)\le2L-m+1\). For even \(h=2b\), all sums of up to \(b\) labels, including different orders, are distinct; in particular \(\binom{k+b}{b}\le bL+1\). All inequalities are uniform in the modulus, including on a critical row where \(L\) is allowed to grow with its length.