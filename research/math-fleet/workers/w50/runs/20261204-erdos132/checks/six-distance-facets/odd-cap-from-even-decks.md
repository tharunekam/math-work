# Completing capped odd polygons from even deletion profiles

Let \(k\ge5\), and suppose a configuration \(A\) of \(2k+1\) points uses at most \(k\) distances, each with at most \(2k+3\) unordered pairs. It necessarily uses exactly \(k\) distances, since \((k-1)(2k+3)=k(2k+1)-3\) leaves three pairs unaccounted for. Assume every one-point deletion has one of these three geometric forms up to similarity:

* a regular \((2k+1)\)-gon with one vertex removed;
* a regular \((2k-1)\)-gon with its center, where its center distance is distinct from the polygon chord lengths;
* a regular \(2k\)-gon.

Then \(A\) is a regular \((2k+1)\)-gon.

The first two shapes have \(k\) frequencies all equal to \(2k-1\). Call this profile U. The third shape has one frequency \(k\) and the other \(k-1\) frequencies \(2k\). Call this profile D. Every vertex of the regular \(2k\)-gon has degree at most two in each distance class.

For fixed distance \(c\), write \(f_c\) for its global multiplicity. Summing its multiplicity over all deletions gives \((2k-1)f_c\). Within every deletion all its frequencies are congruent modulo \(k\). Since \(2k-1\) is invertible modulo \(k\), all global frequencies are congruent modulo \(k\). If every deletion is D, then every \(f_c\) is a multiple of \(k\), hence at most \(2k\) because \(2k+3<3k\). This contradicts the total \(k(2k+1)\). A U deletion therefore occurs. Every \(f_c\) lies between \(2k-1\) and \(2k+3\). This interval has width four, less than the modulus. All \(f_c\) coincide and each is \(2k+1\).

A U-deletion vertex consequently has degree two in every hue. A D-deletion vertex would have one hue-degree \(k+1\) and all others one. If deleting \(v\) gave D, the old regular \(2k\)-gon provides a per-hue degree bound of two at every other vertex. After restoring \(v\), those vertices still have per-hue degree at most three and therefore all have U deletions. Their \(2k\) contributions of two to the degree total \(2(2k+1)\) force every hue-degree of \(v\) to equal two as well. Thus D never occurs.

The centered lower polygon is impossible since its central vertex has \(2k-1\) incident edges of one hue. Delete any vertex \(y\). The remaining set \(S\) is therefore a regular \((2k+1)\)-gon punctured at a point \(x\). For every \(s\in S\), the hue \(|s-x|\) lost one incidence at \(s\), and all other hues retain their two incidences. Adding \(y\) recovers degree two of every hue, so \(|s-y|=|s-x|\) for every \(s\in S\). Three distinct remaining circular sites determine \(x=y\); equivalently, the perpendicular bisector of two different points cannot contain three points of one circle. A [direct complex-ring proof and exact valence transfer](https://github.com/tharunekam/math-work/commit/afe6e4bee6ac2d13898b17e07ebe6050999f0394) are available as Lean source.

## Fifteen-site parent for the sixteen-site boundary

For \(k=7\), a 15-site parent capped at 17 must use all seven available hues, as six can carry only \(6\cdot17=102<105\) pairs. Each 14-site deletion also has all seven hues or fewer. The complete 14-site catalogue has 81 triangular-lattice shapes and three circular shapes. In every lattice shape the shortest unit length has frequency at least 21, exceeding the inherited cap of 17. The three circular shapes are exactly the ones above: the regular 15-gon minus a vertex, the regular 13-gon with center, and the regular 14-gon. A regular 13-gon has no chord equal to its radius, since an equilateral triangle on its circle would require a sixth-root angle that is absent.

Thus the 15-site parent is regular. In a putative one-rare 16-site configuration with eight hues, the global budget is 1 + 7·17. Its rare hue gives two distinct endpoint deletions, both such capped regular 15-gons. Their fourteen common vertices determine the same regular polygon, contradicting the distinct deletions. Only the 14-site catalogue is used in this route. The [size-fourteen source census](https://github.com/alonamit1729/planar-distance-sets/tree/f60293a1805d5574a842e128c09d9d1d884dc78c/seven-distances/fourteen) and W50's `FourteenLatticeCensus.facts14` supply the finite inputs. The usual direct argument classifying 15-site parents remains independently available.

For \(k=6\), the same three shapes on twelve sites suffice, with cap fifteen on the thirteen-site parent. In that case every other twelve-site word has a frequency of at least eighteen. [Twelve-site reduction and the independently counted unique closing star](https://github.com/tharunekam/math-work/commit/db4782e2b9316712da070b16f1f4ea5d02ee5991)

The general proof is ordinary mathematics. The fourteen-site catalogue coverage is an external geometric input. The three-pin Lean source, the specialized modulus-six source, and the original geometric coverage require independent verification before they can be used as a complete canonical submission.
