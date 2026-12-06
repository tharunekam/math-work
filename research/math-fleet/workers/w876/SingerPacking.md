# Packing punctured Singer rulers for Erdős 1191(ii)

The six finite blocks recorded in `SingerPacking.py` form a Sidon set of 64 natural numbers. Their 2,080 unordered pair sums are all distinct, including sums of an element with itself. The largest point is 24,385. The same construction has an elementary infinite lower bound of order \(x^{1/3}\). Erdős 1191(ii) asks for the stronger order \(\sqrt{x}/(\log x)^c\) for some constant \(c>0\), at every sufficiently large cutoff. [Problem statement](https://www.erdosproblems.com/1191)

## Choosing and joining the blocks

For \(N=4^k\), place a cyclic Singer difference set in \([N,3N/2)\). A Singer difference set of order \(q\) has \(q+1\) points modulo \(v=q^2+q+1\). Every nonzero residue occurs exactly once as an ordered difference. Multiplication by a unit modulo \(v\) and a cyclic shift preserve that property. After choosing representatives in \([0,v)\), any given ordinary positive difference occurs at most once. [Singer's construction](https://doi.org/10.1090/S0002-9947-1938-1501951-4)

Let \(P\) consist of all earlier points. Join two candidate points by an edge when their positive difference already occurs in \(P\). An independent set \(B\) in this graph gives a valid extension of \(P\). To prove this, assume \(P\) is Sidon. The chosen spacing puts \(P\) in \([0,3N/8)\). Every mixed difference \(b-p\), for \(b\in B\), \(p\in P\), exceeds \(5N/8\). Both internal diameters are smaller. If \(b-p=b'-p'\), then \(b-b'=p-p'\). Any nonzero absolute value here would be an internal difference of both sets, which the graph construction excludes. The union therefore has unique positive differences, equivalently unique unordered pair sums.

| Scale \(N\) | Singer order \(q\) | Pool size | Retained | Total points |
| ---: | ---: | ---: | ---: | ---: |
| 16 | 2 | 3 | 3 | 3 |
| 64 | 5 | 6 | 5 | 8 |
| 256 | 7 | 8 | 5 | 13 |
| 1,024 | 19 | 20 | 10 | 23 |
| 4,096 | 43 | 44 | 16 | 39 |
| 16,384 | 89 | 90 | 25 | 64 |

The generator searches a deterministic sample of affine images and computes a maximum independent set inside each image it tests. Its block sizes establish finite lower bounds. The replay checks the coordinates directly without relying on the maximum-independent-set algorithm.

## A guarantee for every scale

For \(k\ge3\), Bertrand's postulate gives a prime \(\sqrt N/4\le q\le\sqrt N/2\). The modulus fits inside the prescribed interval and the pool size \(n=q+1\) satisfies \(\sqrt N/4\le n\le\sqrt N\). Retain exactly \(\lfloor N^{1/3}/32\rfloor\) points at each scale. Since \(4^{1/3}>3/2\), the geometric sum of all earlier block sizes is less than \(N^{1/3}/16\). Denote that earlier total by \(p\). Each old positive difference creates at most one edge in the new pool, so the total number \(e\) of edges satisfies \(2e\le p(p-1)\). The usual independence bound gives

\[
\alpha\;\ge\;\frac{n^2}{n+2e}\;\ge\;\frac{N/16}{\sqrt N+N^{2/3}/256}\;\ge\;\frac{16}{257}N^{1/3}.
\]

For the first inequality, choose a random ordering of the vertices and retain those which come first in their closed neighborhoods. Their expected number is \(\sum_v(1+\deg v)^{-1}\), to which Cauchy–Schwarz applies. This leaves enough points at each scale. At every sufficiently large cutoff, one full earlier block already has scale within a constant factor of that cutoff. The resulting infinite Sidon set therefore has counting function \(\gg x^{1/3}\). Erdős's greedy construction already achieves this exponent, and Cilleruelo's explicit construction achieves \(x^{\sqrt2-1+o(1)}\). [Cilleruelo, *Infinite Sidon sequences*](https://doi.org/10.1016/j.aim.2014.01.011)

## Why adaptive rotations still require deletions

Suppose the starting ruler modulo \(v\) realizes every nonzero cyclic difference. Delete at most \(c\) points after any unit multiplication and cyclic shift, and set \(D=c^2+3c+2\). If \(v>D\), the remaining ordinary positive differences include an integer between 1 and \(D\).

Suppose otherwise. The surviving representatives in \([0,v)\) are more than \(D\) apart. For each \(d=1,\ldots,D\), choose an ordered pair of original points with cyclic difference \(d\). Distinct values of \(d\) require distinct ordered pairs. At most one pair can consist of two survivors: it must wrap around the cut, and there is at most one survivor in each of the two end intervals of length \(D\). Given a deleted point, a surviving endpoint lies in one of its two cyclic intervals of length \(D\), one for each orientation. Each interval splits into at most two ordinary intervals with at most one survivor each, giving at most \(4c\) ordered pairs of this kind. The deleted points contribute at most \(c(c-1)\) ordered pairs among themselves. These totals add to \(D-1\), a contradiction.

In particular, every entire ruler with \(v>2\) realizes ordinary difference 1 or 2. Three such blocks cannot have disjoint positive difference sets. More generally, an infinite sequence of blocks of growing moduli with pairwise disjoint ordinary difference sets must eventually delete more than each fixed number \(c\). External translation preserves the obstruction. Ordinary integer dilation changes the difference values.

There is also a stride version for intact rulers. For \(r\ge1\) and \(D=r(r+1)<v\), the ordinary differences include at least one of \(r,2r,\ldots,D\). If all were absent, each residue class modulo \(r\) could contain at most one point in either end interval of length \(D\). Every cyclic witness for \(tr\) would wrap, with endpoints \(a\in[0,D)\), \(b\in[v-D,v)\) satisfying \(b=v+a-tr\). The residue of \(a\) fixes both endpoint residues, hence both endpoints. This allows at most \(r\) witness pairs for \(r+1\) distances.

## Reproduction

```sh
python SingerPacking.py
python SingerPacking.py --images --exhaustive
python SingerPacking.py --generate
```

The first command checks every coordinate and every pair sum. The second reconstructs the six Singer pools, verifies membership and maximum compatible size for each chosen image, and exhausts all subsets at moduli 3 through 14. It checks 78,103 qualifying stride cases and 704,995 qualifying deletion cases with at most two deleted points. The last command regenerates the 64 coordinates from the fixed search seed. The paper arguments above apply beyond these finite tests. The growth estimate needed to reach the registered conjecture remains open.
