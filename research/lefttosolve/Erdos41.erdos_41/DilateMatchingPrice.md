# A nearly total dilate matching forces exponentially large rank price

Let A be a finite B_h set of N nonnegative integers, h≥2, with diameter V=max A−min A. Fix integers p>q>0 and a finite set T of integer labels, write s=|T| and W=max T−min T, and put R=p/q. Let E be the number of ordered pairs (x,y)∈A² with p x−q y∈T. Put
```
d = min(N, N−E+2 binom(s,2)).
```
For nonempty T and every integer j≥1 one has
```
V ≥ R^j ( binom(max(0,N−jd)+h−1,h)/h −1/h
          −(1−R^(−j)) W/(p−q) ).
```
This estimate is independent of the location of the interval containing T. The inessential binomial convention is binom(h−1,h)=0. Its source-overlap input is the B₂ consequence used in [StationaryDilateWordProfiles.md](StationaryDilateWordProfiles.md).

## Finite bound

An h-sum equality can be padded from a two-sum equality using any fixed old site, so A is B₂. For any two distinct labels their records intersect in at most one source and at most one destination. Indeed a common source fixes the nonzero difference of their two destinations, and analogously for a common destination. Delete duplicates until the surviving labeled edges form a partial injection. At most 2 binom(s,2) records are lost: the excess at a site supporting k labels is k−1≤binom(k,2). Thus it has at least N−d edges. At least N−jd vertices start a genuine j-step path, because at each of the j steps a partial injection can reach at most d missing sources from any distinct starting vertices.

From p x_i−q x_(i+1)=n_i obtain
```
x_0=R^(−j) x_j + (1/p) Σ_(i=0)^(j−1) R^(−i) n_i .
```
These initial vertices all lie in an interval of length U=R^(−j)V+(1−R^(−j))W/(p−q). For k integer B_h sites in any real interval of length U, their binom(k+h−1,h) distinct h-sums fit inside an interval of length hU containing at most hU+1 integers. Use k=max(0,N−jd) and rearrange. In particular N−E+2 binom(s,2) is always nonnegative, and the empty set and zero-diameter cases have the obvious direct interpretation.

## Coercivity at the original cubic scale

Along any growing sequence of B_h finite sets or prefixes, if E/N→1, s²=o(N), and W=o(N^h), then V/N^h→∞ on those very prefixes. Indeed for each fixed j the right side normalized by N^h has liminf at least R^j/(h h!). This does not require aggregate counts to come from one fixed sequence, nor does it matter how fast the palette's center moves. More generally, for bounded V/N^h≤D and W=o(N^h) every such matching obeys
```
liminf d/N ≥ sup_(j≥1) (1−(h h! D)^(1/h) R^(−j/h)) / j .
```
For fixed small relative deficit epsilon, taking j=floor(1/epsilon−h/log R) in the finite bound gives the factor of order R^(1/epsilon) epsilon^h, provided the additive palette-width and lattice errors are small compared with (epsilon N)^h. A fixed full-mass cluster profile as in the stationary word theorem implies the same-price divergence by slowly diagonalizing its finite label sets to retain E/N→1, s²=o(N), W=o(N^h). At h=3 this supplies a sufficient finite-profile criterion for the original zero lower cubic density conclusion. There is no assertion that every cubic-capped row develops such a profile.

## Arbitrarily spaced palettes and a word entropy obstruction

Suppose now that the s labels may be very far apart and depend on N, with s fixed. In a genuine j-step path with a specified word of indices, its composite integer label
```
c = Σ_(i=0)^(j−1) p^(j−1−i) q^i n_i
```
determines the source from its endpoint as x=R^(−j)y+c/p^j. Hence the sources for any single c lie in an interval of length R^(−j)V, even if many different label words share that c. More generally if the composites lie in a real interval of length w, their common source region has length R^(−j)V+w/p^j. If the full j-word composite set is covered by b such intervals, then
```
N−jd ≤ b [h! (h R^(−j) V + h w /p^j +1)]^(1/h).
```
This can also be applied to a subfamily of paths with only their actual starting count on the left. For exact composite values w=0.

Take a sequence with V≤D N^h and E/N→1 on s arbitrarily placed moving labels. Label them by a common s-letter alphabet. Complete the surviving partial injection to a permutation as in the stationary word theorem. Along a subsequence the symbolic laws converge to an invariant law π. For any j and any fixed word its cylinder probability is ≤(h h! D)^(1/h) R^(−j/h): the o(N) artificial edges affect only o(N) length-j paths. In particular its Shannon entropy rate is at least (log R)/h, since even the largest cylinder has that exponentially decaying bound. Therefore s≥R^(1/h), including for moving palettes whose diameters are comparable with the full row diameter. More sharply, if C_j(N) counts the distinct j-step composites of the palette, one has liminf C_j(N)≥(h h! D)^(-1/h) R^(j/h) for every fixed j; the covering bound also controls clusters of almost equal composites. This conclusion uses only integer h-sum packing and genuine partial matchings.
