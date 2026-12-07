# Symmetric adjacency matrices from upper-triangular rows

For the 1,063 decoded roots, the twenty potentially nonempty upper-triangular rows take only 203 distinct values across all boards. A 90-bit header per board selects position-specific row codes. Each row contains bits only at vertices greater than its row number.

Let $B=2^{21}$ and $m=1+B+\cdots+B^{20}$. For any $0\leq v<B$, multiplying by $m$ places one copy of the 21 bits of $v$ in each of 21 disjoint consecutive slots. In particular, bit $22j=21j+j$ in the product equals bit $j$ of $v$, for $0\leq j<21$. Put $d=\sum_{j=0}^{20}2^{22j}$ and $c(v)=(vm)\mathbin{\&}d$. This number has a bit at $22j$ exactly when $v$ has a bit at $j$.

For an upper-triangular row $v_i$, the two shifted words $v_i\,2^{22i}$ and $c(v_i)\,2^i$ contribute the two orientations of every edge issuing from that row. The bitwise OR over all 21 rows therefore gives the original adjacency matrix in the registered 22-column representation. This also proves symmetry for any valid input row data.

The physical reconstruction checked every one of the 484 positions in each of the 1,063 original boards, including zero padding. It resulted in 514,492 exact comparisons. With 203 preexpanded column patterns the tables cost 24,274 bytes plus a 665-byte order table. Evaluating the multiplication above removes the 11,191-byte column table, yielding 13,748 bytes including all orders. The previous difference representation uses 12,095 bytes and reconstructs roots along paths of up to eleven entries. Kernel runtime for the row representation remains unmeasured.

An independent Gray-code traversal checked all 2,097,152 possible row patterns against an incrementally constructed scattered mask, with zero mismatches.
