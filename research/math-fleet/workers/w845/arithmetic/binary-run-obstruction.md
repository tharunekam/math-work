# Unbounded binary run signs cannot give a flat product through degree 35

For row \(k\) assign a separate sign to every interval \([j,j+\ell)\) of binary positions, with arbitrary \(j\ge0\) and \(\ell\ge1\). The sign of multiplicity \(m\) is the product assigned to the maximal runs of ones in the binary expansion of \(m\). The empty product gives constant sign \(+1\). Each run may have arbitrarily long internal interactions and arbitrary dependence on its location. All nine rows may choose their parameters independently.

**Proposition.** Sixteen labelled prefixes from these rows are flat through unshifted degree 34. None extends to flatness through degree 35. The coefficient at 35 among the 32 admissible one-degree continuations is \(-5,-3,3,5\), with eight continuations for each value. The corresponding obstruction for the shifted product is at degree 44.

In a single row, its free signs are exactly the entries \(a((2^\ell-1)2^j)\). For every other positive integer \(m\) its maximal runs give strictly smaller multiplicities whose entries multiply to \(a(m)\). Consequently, when reading the nine factors by increasing total degree \(d\), every coordinate first introduced at \(d\) contributes only its own sign to that new coefficient. No lower coefficient changes. The transformation \(X\mapsto -X\) normalizes the first digit in row one. It preserves the family because one can reverse the sign of every run starting at position zero in the odd-weight rows.

The first computation uses this normalization and an ordinary convolution of successively longer partial products. It branches on every newly free run coordinate and retains a branch exactly when the new coefficient is in \(\{-1,0,1\}\). The second computation retains both orientations and treats each partition of \(d\) into parts at most nine as a sign character. Its mask records the run parameters used by that partition. Each of the 62 relevant run signs first appears in a known degree. Once that degree is reached the computation tries both signs and evaluates the partition sum without using coefficients of partial products.

| Unshifted degree | 29 | 30 | 31 | 32 | 33 | 34 | 35 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Normalized surviving assignments | 3,634 | 1,334 | 681 | 2,769 | 143 | 8 | 0 |
| Both orientations | 7,268 | 2,668 | 1,362 | 5,538 | 286 | 16 | 0 |

At degree 35 the only new run parameter is the row-five entry at multiplicity seven. The two choices on each of the eight normalized histories give coefficient \(-3\) eight times and \(-5\) eight times. Since the degree is odd, reversing the orientation negates these coefficients. The unnormalized partition enumeration gives the asserted four-value histogram independently. All 6,615 partitions of 35 fit exactly in the integer arithmetic used here. The source and receipt include an explicit sign tuple flat through 34 and every per-degree count.

This covers the adjacent-digit sign family as an immediate specialization: all its one-bit and adjacent-pair contributions factor across maximal runs. The original nine partition rows may couple different runs. The proposition supplies no obstruction to those unrestricted signs.
