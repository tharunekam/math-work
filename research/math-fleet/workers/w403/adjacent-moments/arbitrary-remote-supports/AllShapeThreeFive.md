# All exceptional triples and quintuples at arbitrary exponent height

For \(n=3\) or \(5\), every finite set \(T\) of \(n\) distinct positive exponents and every finite set \(S\) of odd cardinality \(m\le13{,}333{,}335\) satisfy \(W_1(S)\ne W_3(T)\). There is no restriction on gaps, minimum, maximum, or adjacency on either side. Here \(W_d(T)=\sum_{I\subseteq T}(d)_{|I|}2^{\sum I}\).

With completely unrestricted odd ordinary cardinality, the same exclusion holds for every exceptional triple with largest exponent at most **29,629,648,148,148**, and every exceptional quintuple with largest exponent at most **17,777,788,888,888**. The maximum registered index is one smaller than the displayed exponent. This proves part of @kamijyojapan's registered wide case and also applies to nonadjacent supports. It extends the [adjacent-only triple result](AllHeightAdjacentTriples.md). The [2,001 census](../leading-term/Cardinality2001.md) handles lower ordinary orders and records the canonical contributions of @jknollm and @YizhiJiao. The original weighted-subset representation is due to @RoaringRagnar.

## Low digits and full-order normalization

Fix \(p=n+2\). For \(m\ge2{,}003\), at least one exceptional exponent must exceed 54: otherwise \(W_3(T)<p!2^{54n}\), whereas \(W_1(S)\ge2^{m(m+1)/2}\). In particular the low mask \(B=T\cap[1,E]\) has at most \(n-1\) marks for either \(E=54\) or \(46\). These masks can all be enumerated, with no assumption about the remaining marks.

Equality forces \(L=S\cap[1,E]\) from \(B\): compute \(W_3(B)\bmod 2^{E+1}\), then choose the unique ordinary mask with these bits. Each selected exponent \(i\) changes the moment by \(2^i W_2(\text{previous marks})\), whose multiplier is odd. At the same time the full equality forces
\[
                      M A_m(S)=\frac{p!}{2^{k+1}}A_p(T)
\]
for an integer \(k\) and a mantissa \(M\) of \(m!\) after scaling by a power of two. Write \(A_j(B)=\sum_i e_i(2^{-B})/j^{\underline i}\) for the normalized factor. It lies between 1 and \(j/(j-1)\) for \(j\ge2\). The [fixed-order counting proof](GlobalOrderCounting.md) gives the expansion when new reciprocal weights have total \(w\): the entire increment is at most \(2(w/j)/(1-w/j)\). In this application \(w\le 2^{-E}\).

For each low exceptional mask, the central comparison value before multiplication by a fixed-point unit is
\[
      C(B,k)=\frac{p!}{2^{k+1}}A_p(B)
       =\sum_{I\subseteq B}(p-|I|)!\,2^{-k-1-\sum I}.
\]
The C++ program adds downward-rounded terms; their total rounding loss is at most \(2^{|B|}\) units. It retains an upper allowance \(2^n+16Q/2^E\) for this loss and the entire unconstrained high exceptional tail, where \(Q=2^{69}\). The phase guards include every viable \(k\): \(A_m(S)\le m/(m-1)\), the lower mantissa is in \([1,2)\) with the upper endpoint strictly below 3, and \(A_p(T)\le p/(p-1)\). The deliberately wider retained centers only add comparisons.

For the ordinary side, denote the first two elementary reciprocal sums of \(L\) by \(u,v\). Unknown high ordinary marks change \(u\) by at most \(2^{-E}\) and \(v\) by at most \(2^{-E}\), since the total reciprocal mass is below 1. Terms of degree at least three contribute at most \(\sum_{i\ge3}m^{-i}=1/(m^2(m-1))\). Thus the exact ratio is enclosed by a quadratic calculation. C++ stores \(2^E u\) exactly and a lower approximation to \(2^E v\); adding one low bit makes a downward loss of less than one unit, so the final allowance \(E+2\) includes the entire low rounding and the high-tail change. The Python implementation stores the two exact integers \(2^E u,2^{2E}v\).

C++ recovers the ordinary low bits in unsigned arithmetic by propagating the insertion formula for the first ten needed derivative orders. Terms involving eleven or more distinct positive exponents are multiples of \(2^{66}\), beyond the 54-bit cutoff, so the final derivative row may be kept constant. Python instead computes the complete elementary polynomials of each selected prefix with arbitrary-size integers. The C++ mantissa uses two directed endpoints from \(m=1\) through the last tested order. The independent Python check uses a one-sided mantissa with 88 fractional bits and true lower bound \(z-3m\): upward rounding costs a relative factor at most \(1+2^{-88}\) per step and \(z\le2^{89}\).

Both sweeps use a sorted coarse comparison derived solely from \(1\le A_m(S)\le m/(m-1)\), followed by the rigorous ordinary quadratic and exceptional low-mask enclosures. Each tests all 6,665,667 odd orders from \(2{,}003\) through \(13{,}333{,}335\). The first uses 2,972 candidate mask/phase templates for triples and 1,027,623 for quintuples, including deliberately generous phases. It examines 6,644 and 2,111,255 coarse intersections respectively; none survives the second comparison. The independent scan changes the mask cutoff, mantissa direction, precision, phase set, and representation of the quadratic term. Its 2,164 triple and 179,447 quintuple templates leave 4,924 and 1,100,995 coarse intersections respectively. Every interval is disjoint, independently confirming both full ranges.

For the finite-height alternative, put \(D=13{,}333{,}337\), the first larger possible odd ordinary order. The full ordinary monomial gives \(W_1(S)\ge2^{D(D+1)/2}\) if \(m\ge D\). At exceptional order \(n\), \(W_3(T)<p!\,2^{n\max T}\). It suffices to take \(n\max T+\lceil\log_2(p!)\rceil\le D(D+1)/2\). The ceilings are 7 and 13 respectively.

[Complete C++ verifier](verify_all_shape_3_5.cpp) · [C++ output](all-shape-3-5-cpp.txt) · [Independent Python verifier](replay_all_shape_3_5.py) · [Python output](all-shape-3-5-python.json).