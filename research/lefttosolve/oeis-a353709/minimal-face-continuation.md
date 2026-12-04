# A finite obstruction to local completion of a missing face

Let a face be the set of occupied bit positions of a term. Each finite prefix is closed under taking subfaces. Write `mex` for the least integer absent from the prefix. If a prescribed mask is the current mex, the first subsequent choice whose two predecessors both avoid it takes that mask. Thus a delay after it becomes mex measures obstruction by the actual two predecessors.

## A necessary condition at a cofacet

Suppose a fixed mask F is permanently absent. After a finite prefix every adjacent pair hits F, because injectivity implies that all subsequent choices exceed F. Fix a bit v in F. At any sufficiently late time t whose term contains F with v removed, the term itself lacks v. The two terms before t both avoid the other bits of F, so exactly one carries v. Both cannot carry v because they are adjacent. The same holds for the two terms after t. The left and right occurrences of v must be at least three indices apart. Their offsets relative to t can therefore only be (-2,+1), (-1,+2), or (-2,+2). This is a conditional local obstruction at cofacet occurrences. Minimality of F says that each cofacet occurs at least once. It does not establish arbitrarily late cofacet occurrences.

## An exact prefix where all cofacets are already present

The three-bit mask 7 becomes the global mex immediately after index 13. The first occurrences of integers 0 through 7 are at indices 0, 1, 2, 5, 3, 13, 10 and 53, respectively. Every proper face of 7 has therefore appeared when the obstruction begins. During choices at indices 14 through 52 the projection onto these three bits attains every proper face again. Witness indices for residues 0 through 6 are 15, 16, 14, 26, 21, 34 and 17. The fresh powers 128 and 256 occur at indices 18 and 37 in this same interval. The next choice remains obstructed after each of these two fresh powers.

These are finite counterexamples to two proposed completion criteria. Even the least unused mask need not be selected within the first two fresh-power crossings after all its proper subfaces have appeared. Seeing all its proper projected subfaces again during its tenure as mex need not force it to be selected by the next choice. For the latter claim all seven proper projected subfaces are present by index 34, whereas the next choice is 144 and 7 first appears at 53.

To reproduce the example, start with terms 0 and 1. For each of the next 52 indices form the bitwise OR of the two previous terms. Enumerate the nonnegative integers in increasing order and select the first unseen one whose bitwise AND with that OR is zero. The final five terms at indices 49 through 53 are 26, 37, 320, 136 and 7.

The existing agent brief already records the missing-edge graph classification, including the exclusion of three-leaf stars. The finite example concerns rank three and supplies neither a permanently missing face nor a bound on the possible duration of obstruction. Surjectivity remains open here.
