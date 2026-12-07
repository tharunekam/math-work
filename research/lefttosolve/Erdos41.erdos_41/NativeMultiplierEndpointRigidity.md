# Endpoint incidence graphs at exact multiplier-spectrum equality

Let S={j∈[1,K]:jd is an actual old positive difference} for an arbitrary integer B₃ row A and an integer d≥1. For large K and |S|=ceil(K/2), every recorded label occurs on one and only one edge. We determine exactly which of these actual edges can meet. All remaining endpoints form an ordinary matching.

* If S consists of all odds, the only possible meeting consists of the two largest odd labels concatenating. Having no meetings is also possible.
* In each upper-half-type spectrum with no internal Schur relation, one may concatenate either the two smallest or the two largest retained labels, or neither. Both concatenations cannot occur together.
* In each upper-half-type spectrum with an internal Schur relation a+b=c, the three corresponding edges form one actual triangle on three old vertices. No other meeting is possible.

The minimum total number of old sites among all maximizing spectra is consequently 2ceil(K/2)−3, with equality at every mandatory-triangle type and no unused sites. Among sum-free maximizing spectra the corresponding minimum is 2ceil(K/2)−1. Every alternative in the list occurs on an ordinary finite integer B₃ row of diameter O(K³+dK), at every prescribed stride d. The vertices of A outside the recorded edges are unrestricted. The spectrum, incidence graph and critical constructions are uniform finite assertions.

## Odd spectrum

Two distinct odd edges with a common endpoint cannot both leave it or both enter it, because then an even positive difference ≤K would be native. Suppose they concatenate to the native multiplier g. It is even and >K. Write O for the largest odd ≤K. Every unordered pair p,q of odds in [1,K] summing to g must split the same g-edge, via the native Schur law of ExtremalNativeMultiplierSpectra.md. All its possible old splitting vertices are an odd number of grid steps from its left endpoint, between g−K and K steps. This range has width <K. Two different old splitting points would give an even positive native label ≤K. Thus there is at most one unordered decomposition of g, and its terms must be distinct since no native label has a native double. Write g=2O−2t. The possible pairs are (O−2i,O−2j) with i+j=t, i,j≥0; positivity follows from g>K and O≤K. For t even the middle pair is doubled; for odd t≥3 there are at least two. Thus t=1 and the two joined labels must be O−2 and O.

## The upper-half types

Set L=floor(K/2). In the equality cases of the preceding classification m=min S≥L−1 and at most two members of U=[L+1,K] are missing. Old sites within one residue class modulo d have spacing at least md. Any two incident labels pointing in the same direction have their positive difference in S, and thus belong to an internal Schur triangle already on the list.

Consider two incident labels p,q in opposite directions. Their sum g is native. All its native splits must occur at vertices in its own d-residue progression, by true B₃. When K+25≤g≤2K−25, at least 23 ordered pairs from U have this sum. Even after removing the two missing labels at least nine unordered splits remain. This is impossible: g≤2K, and the spacing md bounds the total number of internal grid sites by at most six for all large K. For g<K+25, all possible split coordinates lie within [m,g−m], of width less than 30. For g>2K−25 they lie within [g−K,K], of width less than 25. In either case there can be at most one split and the two summands must be distinct.

Here is the full short table of unordered splits surviving this last test. In a low pair each displayed offset is added to L; in a high pair it is added to K. An asterisk marks a mandatory low pair whose sum is itself already in S. The column E lists the offsets removed from L to form the lower additions, as in the preceding spectrum formula.

| parity | E | low pairs | high pairs |
|---|---|---|---|
| even | ∅ | (1,2) | (−1,0) |
| even | {0} | (0,1) | (−2,−1) |
| even | {1} | (−1,1)*, (−1,2) | (−3,0), (−1,0) |
| even | {0,1} | (−1,0)* | (−4,−1), (−3,−1) |
| odd | ∅ | (1,2) | (−1,0) |
| odd | {0} | (0,1)* | (−3,0), (−2,0) |

The computation is independent of L for L≥100. In the low band enumerate g=2L+j with −2≤j≤26; its splits have offsets p−L,q−L between −1 and 27. In the high band enumerate g=2K−j, 0≤j≤25; its splits have p−K,q−K between −25 and 0. Reject g whenever a split is doubled or the number of splits differs from one. These two short enumerations also verify the displayed table directly.

An auxiliary observation rules out a true native multiplier g in [3L−12,3L+12] for large L, whether or not it is the sum of two incident labels under current consideration. Such a g has linearly many distinct decompositions as the sum of two retained members of U. Each requires an intermediate old point on its unique g-edge, in violation of spacing at least md.

In a mandatory row of the table, an extra low pair can only use an addend of the mandatory triangle (even case E={1}). The two different low lengths concatenating with that addend must attach on opposite sides, since two same-side neighbors at such similar distances would differ by less than m. Their three-edge chain produces a native gap near 3L. Each high candidate in a mandatory row uses the long edge c of its mandatory triangle. If such a concatenation occurred, the interior division point of that long edge would then generate a native (one low plus one high) distance near 3L. Both possibilities violate the auxiliary observation.

In the other rows there are just two candidate pairs. If both were present, let their sums be g_low and g_high. Direct subtraction from the table puts g_high−g_low in S, within four steps of K. Thus native g_high has its existing largest-pair split and also a split at lengths g_low and g_high−g_low. These unordered pairs differ since g_low>K. All corresponding division points are at distances within ten steps of K from its lower endpoint, contradicting the spacing md. This eliminates their simultaneous presence.

## Actual realizations at cubic diameter

The pure matching on any of the sum-free spectra and the mandatory triangle cases were realized in CriticalMultiplierExtremizers.md at c10cdc07fb2b59047488f6fd9bc4dfae2dbbbe8b. For one optional joined pair of labels p,q let g=p+q>K. Build the two-sheet moment donor using the sum-free labels S∖{p,q} and inspect its full one- and two-pair discrepancy spectra on [−4K,4K] as in that construction. Append the independently count-separated component d{0,p,g}. Its own three-sums are distinct since p≠q are close to each other and p+q>3gcd(p,q) for large K. No difference of this component can equal a four-term donor discrepancy. Indeed the one-sheet labels p and q are absent and cannot be a two-label signed sum from the donor, because S is sum-free. Further g has its unique positive split in S at p,q, and no difference of two donors could exceed K. For the opposite record (two terms in the component, one in the donor) the only additional positive candidates are |p−q|, 2p, 2q, 2g, 2p+q, p+2q. The first is too small for an upper spectrum or is even in the odd case. The two single doubles are absent or exceed K. The last three exceed K. Marker separation excludes cross edges of sizes in d[1,K]. The two recorded labels inside this component now concatenate; all other recorded labels are isolated two-sheet donor edges. The stated physical diameter follows from the donor estimate at inspection limit 4K.