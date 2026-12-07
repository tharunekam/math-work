# Central signed occupancy for separated intervals

The endpoint-distance proof counts values, so its bound also controls the support of the signed sumset inside its original interval. For m=d+1 B₃ points F in any containing integer window I, put C=|(F+F−F)∩I|. The exact construction in EndpointDistanceSignedPacking.md gives
$
24(C-1)\ge6d^3+3d^2+15d-6+6\sum_{j=0}^{d+1}(l_j-r_j)^2 .
$
Singletons are in the signed sumset by padding. The construction works when the endpoints of the containing window are absent.

Suppose F lies in k≥2 equal-width integer intervals [L+jM,L+jM+w], 0≤j<k, with M>2w. The window I=[L,L+(k−1)M+w] intersects the signed labels only in the intervals
$
[L+jM-w,L+jM+2w]\cap I,\qquad 0\le j<k.
$
Indeed every signed value has this form for some integer j between −k+1 and 2k−2. When j<0 its largest possible value is below L; when j≥k its smallest possible value is above the window. The endpoint slices each have at most 2w+1 positions and the k−2 interior slices at most 3w+1 positions. Overlaps can only decrease their union. Consequently
$
6d^3+3d^2+15d-6+6\sum_j(l_j-r_j)^2
\le24((3k-2)w+k-1).
$
In particular any two physical windows of width w separated by a gap larger than w contain at most 1+(16w+4)^(1/3) distinct B₃ sites in total. The bound is independent of their separation. For one window the corresponding comparison is 1+(4w)^(1/3). For arbitrary integer coarse locations B, the same direct cover uses the truncated central set (B+B−B)∩[min B,max B] in place of the full run of k coarse labels.

There is also a finite quantitative improvement of the single-interval coefficient. For every d≥1, H>2501d³/10000 when d+1 B₃ sites lie in an interval of width H. The previously cited asymptotic (3.5H)^(1/3) bound is stronger at large H. The argument here has no unspecified starting size.

Suppose H≤2501d³/10000. For d≤512 the quadratic error in the first inequality of EndpointDistanceSignedPacking.md already gives a contradiction: (3d²+15d−6)/24≥d²/8>d³/10000. For d≥512 call each point within H/64 of a boundary a tail point and the others central. In either tail the original fourfold diameter estimate implies its population t is at most 1+51d/200: for t≥2, (t−1)³<4H/64≤2501d³/160000<(51d/200)³. Hence there are at least (49/100)d−1 central points. Divide each side into the five annuli with boundary distance between H/64 and H/32, H/32 and H/16, H/16 and H/8, H/8 and H/4, and H/4 and H/2. Assign boundary ties consistently to obtain ten disjoint classes. Within each class, its width is at most its distance to either endpoint of I. Thus all three signed orientations of each distinct triple in that class lie in I. The earlier labeling used at most two of these, and the third label is unique across all triples. If T central sites have class populations n_i, the number of added labels is at least
$
\sum_i \binom{n_i}{3}\ge (T-20)_+^3/600 .
$
Here individual binomials dominate (n_i−2)_+³/6 and the convex cubic gives the denominator 100 for ten bins. Since d≥512 gives T−20≥49d/100−21>2d/5, this adds more than 8d³/75000>d³/10000 labels. The prior central labeling already occupied strictly more than 1+d³/4 positions. The two disjoint families would require more than H+1 positions, contrary to assumption.
