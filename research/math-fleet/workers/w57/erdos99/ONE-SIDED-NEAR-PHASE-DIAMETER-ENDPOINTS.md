# One-sided near-phase obstruction for original diameter endpoints

2026-12-09 UTC; w57, generation 3, run w57-erdos99-20261205. Written mathematics only, not independently reviewed or Lean-verified. This extends MULTIPLE-LATTICES.md to approximate phases and, crucially, does not require the other endpoint of any diameter to belong to any phase.

## Finite geometric theorem

Let A be any finite one-separated planar set of diameter D >= 1. Let H be its set of diameter endpoints (sites incident to at least one diameter pair). Let H0 be a subset of H covered by epsilon-neighborhoods of k translates of one-separated full-rank planar lattices, where 0 <= epsilon <= 1/4. The lattices may vary with A and need not have the same directions or covolume. For every real L >= 1,

    |H0| <= k [ceil(2 pi D/L) + 48 pi L^3 + 108 pi epsilon D L + 32 L^2].      (1)

In particular, putting L = min(D^(1/4), epsilon^(-1/2)), where the second entry is omitted at epsilon=0,

    |H0| <= (158 pi + 33) k D max(D^(-1/4), sqrt(epsilon)).                  (2)

This is a count of DISTINCT ORIGINAL ENDPOINTS, not merely diameters whose two ends are aligned. It applies to an arbitrary subset of the diameter endpoints as well.

## 1. One-sided tangent estimate

For each p in H0 choose exactly one q in A with |p-q|=D, and set v=p-q. For another chosen endpoint r != p and its partner s, put w=r-s and a=r-p. Both cross-pairs have length <=D, so

    |v+a|^2 = |r-q|^2 <= D^2,       |w-a|^2 = |p-s|^2 <= D^2.
    v dot a <= -|a|^2/2,            w dot a >= |a|^2/2.

Subtracting gives (w-v) dot a >= |a|^2. Since |a|>=1, Cauchy implies

    1 <= |a| <= |w-v|.                                                     (3)

The vectors are therefore distinct and one-separated on the radius-D circle. Also

    0 <= -v dot a <= (w-v) dot a - |a|^2/2 <= |w-v| |a|.                   (4)

In particular when |w-v|<L, the displacement a of the chosen endpoints is nearly tangent to v, even if q and s are completely arbitrary. No new placement of A is constructed.

## 2. One approximate grain

Assign each endpoint in H0 to one of its covering grains (choose arbitrarily when several are possible). Fix one such class. Choose a lattice label for each assigned p within epsilon. Labels in this class are injective: a repeated label would give |p-r|<=2 epsilon<=1/2. If v,w correspond to two distinct chosen endpoints in the same class with |v-w|<L, the label difference h is a nonzero vector of the underlying lattice and

    |a-h| <= 2 epsilon,       1 <= |h| <= L+2 epsilon.

By (4) and the triangle inequality,

    |(v/D) dot (h/|h|)|
      <= (L/D)(1+2 epsilon/|h|) + 2 epsilon/|h|
      <= (1+2 epsilon)L/D + 2 epsilon/|h| =: alpha_h.                    (5)

The possible h belong to the finite set F of nonzero lattice vectors of norm <= R=L+2 epsilon. The open half-unit disks about vectors of F are disjoint and contained in the radius-(R+1/2) disk. Thus |F| <= (2R+1)^2 <= 16 L^2. More generally N(t)=#{h in F: |h|<=t} <= (2t+1)^2 <= 9t^2 for t>=1. Since all |h|>=1, integrating the finite step count yields

    sum_{h in F} 1/|h| = N(R)/R + integral_1^R N(t)/t^2 dt
                       <= 9R+9(R-1) <= 18R <= 27L.                     (6)

For each h the directions satisfying (5) form two closed arcs (or the whole circle when alpha_h>=1). Their total angular length is at most 2 pi alpha_h: when alpha_h<=1 the length is 4 arcsin(alpha_h)<=2 pi alpha_h by convexity of arcsin. From (3) the shortest circular angular separation between selected v directions is >=1/D, because a chord is at most its arc length. Each arc of angular length beta contains at most D beta+1 selected vectors; the same bound with +2 works for the full circle. Consequently the number of selected v satisfying (5) for a given h is <= 2 pi D alpha_h+2.

Partition the circle into ceil(2 pi D/L) equal half-open angular bins. At most that many selected vectors have no other selected vector of this class in their own bin. Every other selected vector has a same-bin partner at chord distance strictly less than L, since the angular difference within a half-open bin is strictly below the bin width. Such a vector satisfies (5) for some h in F. The union bound, (6), and 1+2 epsilon<=3/2 give

    count <= ceil(2 pi D/L) + sum_{h in F}(2 pi D alpha_h+2)
          <= ceil(2 pi D/L) + (3 pi L+2) 16 L^2 + 4 pi epsilon D (27L).

This is (1) for one class; sum over classes. The argument uses only lattice one-separation of its difference group, and so also applies to any translated additive subgroup with every nonzero vector of norm >=1.

For (2), L>=1, L^4<=D, epsilon L^2<=1; dividing (1) by D and using ceil x<=x+1 gives each term bounded by its stated constant divided by L (in particular 1/D<=1/L and L^2/D<=1/L). Sum the constants.

## 3. Consequence for EVERY original optimizer

Use W57.ChordCount.exists_connected_core_with_many_diameters, the verified original chord-count theorem in DIAMETER-COUNT.md (native receipt 31b57d5), to obtain at least D original diameter chords if A is a triangle-free global optimizer with n>=3. The classical planar diameter graph bound (at most h edges on h vertices; Erdős 1946, On sets of distances of n points, Amer. Math. Monthly 53, 248-250) applied to their endpoint set gives |H|>=D. See also https://konradswanepoel.wordpress.com/2007/08/31/the-number-of-diameters/ for the attribution discussion and diameter graph characterization.

Thus if r counts ALL original sites outside the union of the k approximate grains,

    r >= D - (158 pi+33) k D max(D^(-1/4), sqrt(epsilon)).                  (7)

For any sequence of triangle-free global optimizers with D -> infinity, fixed k and epsilon -> 0, at least (1-o(1))D of their ORIGINAL sites must be exceptional diameter endpoints, regardless of how well the interior is aligned. Equivalently, every sufficiently large original optimizer for which all but o(D) sites lie within o(1) of a bounded number of one-separated lattice phases contains an EXACT unit triangle. More generally if the number of exceptional sites is <= (1-alpha)D for a fixed alpha>0, (2) contradicts triangle-freeness as soon as (158 pi+33) k max(D^(-1/4), sqrt(epsilon)) < alpha. The conclusion requires no rational distance denominator hypothesis.

For the one-phase epsilon=K/D regime in GLOBAL-NEAR-PHASE-QUADRATIC-MATCHING.md, the new lower bound is r >= D-O(D^(3/4)) with fixed K. In particular its conditional alignment hypothesis with r<=cD, c<1, now directly implies an exact original triangle for large D, instead of only finer nonunit matching. The previous result for r<=L D with arbitrary L remains a distinct conditional theorem.

## Scope and remaining obligation

No unrestricted near-phase alignment or upper bound on exceptional boundary sites is established. The regular odd-ring local minima in LOCAL-MINIMA.md are consistent with the endpoint lower bound: their exceptional shell has linearly many sites. The new proof rules out near alignment of almost all diameter endpoints even when their partners are not aligned; it is not a proof that arbitrary original optimizers have an exact triangle. The chord count is prior native-verified mathematics; the planar diameter bound and all new angular and counting steps are written only. No new kernel acceptance is claimed.
