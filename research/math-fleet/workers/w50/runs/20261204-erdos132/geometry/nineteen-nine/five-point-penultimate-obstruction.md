# A common diameter mate prohibits a third penultimate contact

Let D>L>0 be the largest two distances of a finite planar board, and assume D≤√2 L. Suppose a site u that is not a diameter endpoint has three distinct penultimate neighbors A,B,C. If A,B are at distance at most L and have a common diameter neighbor V, this is impossible.

Scale L to one. Put A=(−s/2,0), B=(s/2,0), u=(0,h), V=(0,k). Here 0<s≤1, h²+s²/4=1 and k²+s²/4=D². Reflect the plane to make h positive. Thus h≥√3/2. Since D>1, |k|>h. The bound |uV|≤1 excludes k<0, so k>h.

If |VC|≤1 and C=(x,y), subtract |uC|²=1 from |VC|²≤1 to obtain y≥(h+k)/2. Therefore

    |CA|²+|CB|² = s²+4hy ≥ s²+2h²+2hk
                          = 4+2h(k−h) > 4.

Both summands are bounded by D²≤2, a contradiction. In the remaining case |VC|=D, the distinct circles of radii one and D centered at u and V would contain A,B,C. Subtraction of their equations gives y=0, and then x=±s/2, contradicting distinctness.

The inequality is valid at D=√2 L. This argument strengthens the earlier polygon-corner proof by requiring one common mate. It applies independently of the induced-matching estimate or the second common mate.

In a hypothetical one-rare nineteen-point board, the previously closed D≥√2 L range supplies the required upper bound. Its diameter graph has vertex cover at least five. A triangle in a planar diameter graph allows only leaves off that triangle, so it would have cover at most three. Thus the diameter graph is triangle-free and any two vertices with a common diameter mate are at distance at most L. Every outsider u has |uV|≤L. Consequently an outsider with at least three penultimate neighbors must see old vertices whose diameter neighborhoods are pairwise disjoint.

For the ten-endpoint path 194, every consecutive block of three contains a pair with a common diameter mate, including the four corners left by the earlier argument. All old sites are active, so the cyclic contact-interval property implies that every outsider has at most two contacts. This yields the same degree bound for both surviving ten-endpoint diagrams. The normalized algebraic implications are supplied in FivePointGap.lean, with verification pending.
