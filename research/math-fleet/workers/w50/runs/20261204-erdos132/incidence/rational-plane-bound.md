# Rare distances in rational planar configurations

For a finite set of $n$ points with rational coordinates, let $R$ count the distinct positive distances occurring between at most $n$ unordered pairs. The theorem `Erdos132.GaussianLatticeRare.rational_coordinates` proves $n \le 2^R$ using the canonical definition of `rareDistances`. Five points with rational coordinates already determine at least three rare distances.

Clear a common denominator to regard the points as Gaussian integers. For two distinct points, the 2-adic valuation of their squared distance is the first place where their base-$(1+i)$ addresses have different bits. At a fixed valuation, gather points with the same preceding bits and split each group by the next bit. The edges having that valuation are exactly the red–blue edges within those groups.

Choose the greatest distance at each occupied valuation. In each group, its edges are among the farthest red–blue pairs. The planar bichromatic diameter theorem bounds the number of such unordered pairs by the number of points in the group. Summing over disjoint groups shows that the chosen distance is rare in the whole set. Different valuations give different chosen distances. Finally, the bit taken at each occupied valuation distinguishes every pair of points. With $s$ occupied valuations there are at most $2^s$ such bit strings and at least $s$ rare distances.

The same argument applies when squared distances agree, up to a positive common scale, with an integral form $a^2+(4c+1)b^2$. Its nonzero values have the same 2-adic valuation as $a^2+b^2$ in the checked displacement model. The separate Eisenstein result uses the missing-trit hypothesis stated in `EisensteinRare.lean`.

The first rational-plane transcript is in `../receipts/rational-plane-bound.json`. The weighted-form and Eisenstein transcripts are in `../receipts/quadratic-eisenstein-lattice.json`. The rational result concerns a restricted class of Euclidean configurations. The unrestricted Erdős 132 question remains open.
