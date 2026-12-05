## A period obstruction for the candidate seven-row trace

The temporal words of its first four columns, taking phase zero in the least-significant bit, are $110,35,61,85$. For any pair of seven-periodic adjacent columns $(b,c)$ with sites increasing to the right, their next pair on the left is
$$F(b,c)=(Tb\ \mathsf{xor}\ (b\lor c),b),\qquad (Tb)_t=b_{t+1\bmod7}.$$
This is the Rule 30 update solved for its left input. It lets us check how far the four-column trace can extend through columns that all have time period seven.

Encode a column pair as $b+128c$. Starting from $110+128\cdot35=4590$, the left predecessor map reaches a 15-cycle after exactly six transient steps. More precisely, the numbers of preimages under $F^j$, for $j=0$ through $17$, are
$$1,8,48,44,36,40,60,83,83,117,88,78,36,36,48,56,20,0.$$

A legitimate whole-line extension of the prescribed trace, should it exist, must therefore have **at least one site from 4 through 18 whose temporal column is not seven-periodic**. Otherwise the pair at sites 17 and 18 would map to $(110,35)$ under $F^{17}$. A spatially periodic initial row is impossible for this candidate: periodicity in space persists under the homogeneous update, and seven-periodicity of two adjacent columns propagates left via the displayed formula. Iterating around the spatial period would give seven-periodicity at every site. Other traces of the same optimal white density can have different temporal words.

The accompanying finite enumerator is `seven_right_ancestors.mjs`. The separate viability tables allow later columns to evolve with periods different from seven, or without fixed periods. They remain nonempty through width 23, in agreement with this obstruction.
