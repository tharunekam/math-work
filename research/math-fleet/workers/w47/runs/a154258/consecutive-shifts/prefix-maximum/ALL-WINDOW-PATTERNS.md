# Finite reduction of arbitrary same-parity window patterns

For H≥1 choose any integer K≥6 satisfying H<F_(K−3). Let R_K be the admissible shifts with 2≤s≤2K and 2≤t≤K. Fix an anchor parity e. For every integer a≡e mod 2 there is an integer b≡e mod 2 for which

    {0≤j<H : a+j ∈ S} ⊆ {0≤j<H : b+j ∈ R_K}.

Consequently the inclusion-maximal H-bit patterns, with the anchor parity fixed, are exactly the same for the infinite shift set and the finite rectangle. This determines every monotone property of the window pattern and the exact minimum number of same-parity translates needed to cover an H-site interval.

Choose one witness for each distinct point of the window and let T be the greatest square index used. An empty window needs no witness and a singleton can be moved to 2 or 3 with an even translation. Consider at least two distinct points.

* If T>K, two distinct chosen points with square indices T and u<T differ by less than F_(T−4), since F_(T−4)≥F_(K−3)>H. The near-collision theorem in ../../shift-difference/NearDifference.lean forces the lower-square point to equal F_T². Thus the cluster is a subset of that optional bare square together with F_T²+F_s from its top row. If the bare square occurs, every top-row F_s is smaller than H. Otherwise at least two different top-row Fibonacci values occur, so their largest index v satisfies F_(v−2)<H. In either case every needed top-row ordinary index is at most 2K. Translate F_T² to 9 or 64 according to its parity. The new square index 4 or 6 belongs to the rectangle; admissibility of every top-row point is preserved. Both bare square values are also admissible rectangle points, since 9=F_6+F_2² and 64=F_10+F_4².
* If T≤K and all ordinary indices agree, move their common Fibonacci value to F_2 or F_3 of the same parity.
* Otherwise take a point with greatest ordinary index v and one with a smaller ordinary index. Their Fibonacci terms differ by at least F_(v−2), while their full shifts differ by less than H and their square terms differ by at most F_K². But F_K²+H < F_K²+F_(K−1)²=F_(2K−1). Strict increase of Fibonacci values from index 2 gives v≤2K. The original points themselves are already rectangle elements.

Every nonempty rectangle mask has an anchor of the form b=x−j with x∈R_K and 0≤j<H. Enumerate those integers, restrict to the requested parity, and discard subset masks to find the finite maximal family. Every rectangle mask at b is already a subset of the infinite mask at b. Together with the forward containment this gives equality of the two maximal families.

For r arbitrary integer translates with prescribed common parity, bounded searches also determine the longest cover. The stock result CoreFibModOccupancy.lean bounds the number of shifts in every F_(6k)-site window by 24k²−13k. Choose k large enough that F_(6k)>r(24k²−13k); no r translates cover that whole window. Monotonicity in H gives a terminating binary search below the explicit cap. For actual prime summands any failed cover is likewise impossible. A positive cover from arbitrary translates becomes a prime construction when explicit odd primes realizing it are supplied, as done through r=6 in FOUR-TO-SIX-PRIMES.md.
