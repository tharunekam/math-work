# One infinite subsequence with uniform polynomially many pairwise cubic increments

For every ordinary infinite B₃ sequence a of natural numbers in increasing order and every prescribed starting index b, there is ONE increasing infinite set of ranks S beginning at b with

    a(y)−a(x) > (y−x)³      for every x<y in S.

Write L=35,202,141,973,725 and R_j=L·3375^j. For each j≥0 at least 8^j distinct ranks of S lie in the fresh shell (b+R_j,b+R_(j+1)]. In particular the mth subsequent rank after b is at most b+L·3375²·m⁴ for every m≥1, uniformly in the sequence and b. The sharper exponent is log₂15≈3.90689, since 3375=15³ and 8=2³. Equivalently the lower counting growth exponent in every such anchored construction is at least 1/log₂(15)=log(2)/log(15).

The common-rectangle grid proves that whenever U+V≤t·s, with s=17,769,884,893, all ranks [b,b+U] are adjacent to every rank in an interval of width V lying strictly to their right and inside [b,b+tL]. For stage j choose U=R_j, V=3375^j and t=3375^(j+1). The fit follows from the fixed integer inequality L+1≤3375s. The right interval has width 15^(3j). The independent fifteen-cell packing theorem supplies 2^(3j)=8^j mutually adjacent ranks in it. Choose one such finite block at each stage. The blocks are disjoint, and all earlier blocks sit inside the prescribed initial interval for every later stage. Consequently S, the union of all blocks together with b, has the asserted pair property across stages as well as within them.

For the index estimate take the least j≥0 with m≤8^j. By the end of stage j there are at least m subsequent ranks. For j≥1, (8^(j−1))⁴≥3375^(j−1) and m>8^(j−1), yielding the stated uniform quartic bound. Replacing 4 by log₂15 gives the same estimate by exact exponentiation. For m=1 the stage-zero bound suffices.

The counting claim concerns ranks in one coherent infinite subsequence. The available unconditional cubic-price constant and these cubic-increment results do not resolve the arbitrary-price conjecture.
