# Squares tiled by a translated consecutive block

For short sides $t+1,\ldots,t+n$, let $S$ denote the square side and let $A$ denote the sum of the $n$ oblong areas. Direct summation gives

$$12A=n\left(3(2t+n+2)^2+n^2-4\right).$$

For $n=m^2$, every square therefore gives a factor pair

$$[2S-m(2t+n+2)][2S+m(2t+n+2)]=n(n^2-4)/3.$$

For instance, labels 4 through 28 have area $90^2$ and their pair is $15\cdot345$. This is an arithmetic candidate.

## A finite geometric search

Count the number of rectangles crossed by each horizontal and vertical unit line through cell centres. The sum over the $2S$ lines is $n(2t+n+2)$, since a $k\times(k+1)$ oblong contributes $2k+1$. For $n\ge3$ the area identity shows the mean line count is strictly below $\sqrt n$. Choose a line of cardinality $r<\sqrt n$. Every rectangle has dimensions between $t+1$ and $t+n+1$, so

$$\sqrt n(t+1)<S\le r(t+n+1).$$

Multiplication by $\sqrt n+r$ gives $(n-r^2)(t+1)<rn(\sqrt n+r)<2n^2$. Therefore every possible shift satisfies $t+1<2n^2$. For lengths one and two the areas lie strictly between adjacent squares or equal twice a nonzero square, respectively.

The arithmetic search then bounds the cardinalities of individual lines using distinct labels. A line meeting $r$ rectangles has width between $r(t+1)+r(r-1)/2$ and $r(t+n+1)-r(r-1)/2$. The aggregate line count has to fit those bounds. Seventeen block/side triples survive through length 200. For lengths 3 through 63 only four pass.

* Labels 5–10 on side 20 have no valid projection after all nine admissible first boundaries.
* Labels 2–17 on side 44 have no valid projection after all 12,115 admissible first boundaries.
* Labels 36–58 on side 230 allow four or five rectangles per line, so exactly 115 of the 460 lines would meet four rectangles. Each four-rectangle line must have widths 56,57,58,59 from labels 55,56,57,58. The single tile 55 can meet at most 55 such lines over both axes, since it contributes width 56 along just one axis. This excludes the tiling.
* Labels 4–28 on side 90 are under geometric search.

The recorded contact graphs, full-width bands, corner placements and minimum-size panel partitions describe finite subfamilies of the open side-90 case.
