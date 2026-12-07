# Intrinsic field rank forces physical rare labels even after adding arbitrary sites

For finite B⊆A in the Euclidean plane, let h=|B|≥2, n=|A|, R the number of realized distances with at most n unordered pairs, and d the transcendence degree of the squared-distance field of A over that of B. The exact combined inequality is
\[
    h(h-1)+(n-1)h\,d\le n(n-1)+2(n-1)R .
\]
In particular d≤[n+2R]/h−(h−1)/(n−1). For fixed positive density h/n→δ and R/n→r this gives limsup d ≤(1+2r)/δ−δ. A half-size base loses at most one transcendence degree when R=o(n). A larger fraction than (sqrt5−1)/2 loses none under that rarity assumption. These are unrestricted finite configurations; the quantity d is the actual relative field rank of their Euclidean squared distances.

To combine the previous proofs, choose the automatic retained tower outside successive quadratic closures of an initial normalized base field. Let s be its number of chosen sites, D0 and D1 the start/end numbers of distinct squared distances, b its single-generator count, M the maximum number of pairs on a fixed base reflection, t=n−h−s the number of unused sites. The sharp reflection argument gives D0+sh+C(s,2)≤D1+bM, 2M≤h and d+b≤2s. Consequently \(2D_0+hd+2\binom{s}{2}≤2D_1\). The ambient charging argument supplies
\[
  2(n-1)D_1+t(t+1) \le 2(n-1)(D_0+R)+2s+2tn .
\]
Multiplication and elimination give the preceding bound with the *additional* nonnegative terms s(s+2h−3)+2(n−1)C(s,2) on the left. The stated coarse form follows by dropping these terms. In the solved normalization the conjugation-stable algebraic closure contains the coordinates of the base, each stage introduces one or two field generators, and passing to a positive planar similarity preserves all unordered multiplicities. The companion Lean source draws directly on the explicit physical insertion and intrinsic matroid-rank modules, and the final bound has none of those auxiliary choices as hypotheses.

A separate application with an independently certified restriction on which single-generator steps can have any reflection collision must keep track of that hypothesis. In particular the generic numerical inequality here gives the reciprocal golden ratio for vanishing d by itself, not sqrt(2)−1.
