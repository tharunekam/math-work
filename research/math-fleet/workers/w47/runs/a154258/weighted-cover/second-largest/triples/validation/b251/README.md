# B251 grouped-lift and finite-instance audit

The checker enumerates the Fibonacci periods of every odd prime through 251. It factors their joint period, rebuilds every stride and replays each lift group with exact rational arithmetic. For each removed prime it independently computes the marginal histograms of the three linear residues and of the square residues, then computes their cyclic convolution. This gives the largest failed fraction over all choices of the two starting index classes and the forbidden residue.

The finite source obligations share a search precisely when their ordered prime lists, reduced strides, parity, sample count, seed and span agree. Equality of these data yields equality of every row in every column. The checker constructs the full residue-class bit matrices for all ten distinct cases. For each stride, each core prime and each parity it also checks twelve sampled rows directly with Fibonacci fast doubling at the original large indices. The matrix hash encodes the sample and column counts as little-endian 32-bit integers, then each prime as a 32-bit integer and the row-index bit mask of each residue in ascending order. Every mask uses exactly 2,048 little-endian bytes.

The finite `cover=0` outcomes in this receipt come from the primary B251 search. This audit covers the reduction of the 30 obligations to those ten outcome records, together with every lift cost and the arithmetic consequence of the prime lower bounds. The B151 companion audit contains a separate exhaustive finite-core implementation and its completed replay at that bound.

```
python3 check.py > /tmp/b251-map.json
cmp /tmp/b251-map.json receipt.json
```
