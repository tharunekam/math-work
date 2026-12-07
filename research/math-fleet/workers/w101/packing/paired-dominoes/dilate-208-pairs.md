# Integer dilations of the 208-square

The 208-square in `two-boards-with-208.json` consists of twelve rectangles of size \(2j\) by \(4j\), possibly rotated. Each initially contains the oblongs with labels \(2j-1\) and \(2j\). The values of \(j\) are 3, 4, 5, 16, 20, 21, 22, 24, 26, 28, 29, 30.

Multiply every block coordinate by a positive integer \(q\). Each block now has short side \(d=2qj\) and long side \(2d\). Cutting the long side into \(d-1\) and \(d+1\) gives the oblongs with labels \(d-1\) and \(d\). The blocks still tile their entire outer square, of side \(208q\). Within each pair the areas sum to \(2d^2\), and different block indices give disjoint pairs of labels.

This gives arbitrarily many pairwise disjoint square inventories. For example, take \(q=1,11,11^2,\ldots\). The largest label in one such board is \(60q\) and the first label in the next is \(66q-1\). Covering the intervening labels is an additional constraint of the registered problem.

Run `node dilate-208-pairs.mjs` to emit the coordinates and raster-check the first eight squares. The eight raw masks were compared with 1,452,589 distinct original physical square masks decoded from 1,497,389 source rows. None occurred in that comparison. The input catalogue is pinned by `refine-catalogue-with-208.py` and its companion manifest at commit `7c85d96fb3fe53a18586f6f26da896938ad13420`.

## A bound for a finite catalogue of paired templates

Let every base scale in a catalogue be at most \(B\), and assume each template contains a scale at least two. For \(M\ge 2B>0\), Bertrand's postulate gives a prime \(p\) with \(\lfloor M/2\rfloor<p\le M\). It exceeds \(B\). Suppose a dilated template contained \(p=dj\) while all its scales were at most \(M\). If \(d=1\), the base scale \(j=p\) exceeds the catalogue bound. The other possible divisor is \(d=p\). Some base scale \(u\ge2\) would then give \(du\ge2p>M\). Thus these dilations cannot even cover all scales \(1,\dots,M\), including when overlaps are allowed. The unrestricted oblong problem permits further constructions.
