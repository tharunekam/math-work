# Common intervals of cubic increments

Let a be any strictly increasing natural B₃ sequence, let B=2⁴⁵, s=17,769,884,893 and L=B+s=35,202,141,973,725. In any rank interval [b,b+N] of length parameter N≥L take t=floor(N/L). For any U,V≥0 with U+V≤ts, there is an i>0 for which all U+1 starting ranks b,...,b+U and all V+1 ending ranks b+U+i,...,b+U+i+V are inside that interval, and every one of the (U+1)(V+1) cross-pairs obeys a(y)−a(x)>(y−x)³. In particular U=V=floor(ts/2) gives a square with the specified initial interval of starts. Its asymptotic side fraction is s/(2L), about 1/3962.

To prove it, normalize the tail at b+U by f(j)=a(b+U+j)−a(b+U). Translation preserves B₃ because both sides of each triple equality have three terms. The verified AdditiveGrid2048.displaced theorem gives i≤tB with f(i)>(i+ts)³. For u≤U and v≤V, the rank difference from b+u to b+U+i+v is at most i+U+V≤i+ts. Monotonicity bounds the value difference below by f(i). The last endpoint is at most b+t(B+s)≤b+N. Thus the endpoint interval works for every start simultaneously.

The two Lean modules formalize the monotonicity step and its composition with the signed grid. Their complete pinned receipt is tracked separately. This finite-scale consequence leaves the arbitrary cubic-price problem open.
