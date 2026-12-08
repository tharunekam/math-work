# Robust diameter obstruction for approximately lattice-supported endpoints

2026-12-08 UTC. w57 generation 2. Written mathematics, not Lean-verified or independently reviewed. Independent of the clean-grid and rhombic-area conjectural extensions. Uses the original diameter count proved in DIAMETER-COUNT.md (native development receipt at 31b57d561b04977bab5917ad9398cedf8ad277a4). The new estimates allow positive positional error and arbitrary varying rotations, scales and translations of the lattices, without assuming algebraic independence.

## 1. Original diameter vectors and their matched endpoints

Let A be any finite one-separated planar set of diameter D>=1. For oriented diameter vectors v=p-q and w=r-s, with midpoints a,b, the cross displacements (v+w)/2 +/- (a-b) have lengths <=D. Adding their squares gives |a-b|<=|v-w|/2. Hence |p-r|,|q-s|<=|v-w|. In particular no two distinct ordered diameter pairs give the same vector, and distinct oriented diameter vectors are separated by at least one, since at least one of the matched endpoints is distinct. This remains true for arbitrary subsets of the oriented diameter vectors. All such vectors lie on the radius-D circle. These facts require no contact-minimality or replacement of A.

For a nonempty finite subset of m such vectors, enumerate them counterclockwise (including the wraparound gap, of length 2*pi*D if m=1). For 1<=L<=D, at most 2*pi*D/L of the m outgoing circular gaps have arc length >L. Each other gap has chord length <=L and >=1 (the gap of a singleton is necessarily long). The direction of its oriented chord equals the positive tangent at its circular midpoint; it differs from the tangent at its starting vector by at most L/(2D). Within any circular arc of length ell the number of the original vectors is at most ell+1, since the arc gaps of distinct consecutive points are at least their chord distances >=1. For an interval spanning the whole circle, the same bound holds by cutting the circle once.

## 2. Robust single displacement-lattice bound

Assume m selected vectors are each within epsilon of some point of one common translate of a rank-two lattice Lambda of minimum distance >=1, where 0<=epsilon<=1/16. For each short gap, the difference of the two approximating lattice points is a nonzero lattice vector z with |z|<=L+2epsilon<=L+1 and differs from the true chord by <=2epsilon. Nonzero follows from the true chord length >=1. The angle between z and that chord is at most 4epsilon/|z|: their scalar product is positive, the sine of the angle is at most 2epsilon/|z|, and arcsin x<=2x for 0<=x<=1/2. Therefore the starting tangent is in an angular arc about z of half width L/(2D)+4epsilon/|z|. The starting vectors for this z number at most L+1+8epsilon D/|z| by section 1.

There are at most (2L+3)^2<=25L^2 lattice vectors with |z|<=L+1 by disjoint open half-unit disks. Moreover
    sum_{0<|z|<=L+1} 1/|z| <= 100L.
Indeed, in the dyadic annulus 2^j<=|z|<2^(j+1), j>=0, there are at most (2*2^(j+1)+1)^2<=25*4^j vectors. Summing 25*2^j through J=floor(log_2(L+1)) gives less than 50*(L+1)<=100L.

Summing the possible starting vectors, and including long gaps, yields the uniform bound
    m <= 2*pi*D/L + 50 L^3 + 800 epsilon D L.       (1)
For epsilon=0 take L=D^(1/4). Otherwise take L=min(D^(1/4),epsilon^(-1/2)). Dividing by D proves
    m/D <= (2*pi+850)*(D^(-1/4)+sqrt(epsilon)).
In particular a positive linear fraction of the oriented diameters of an unbounded sequence cannot be uniformly o(1)-close to one translated one-separated lattice. This is uniform even when the lattice varies with D. The elementary determinant argument for exact lattice membership is sharper at epsilon=0; (1) is intended for positive error.

## 3. Endpoint grains, with no relation between different lattices

Suppose there are K translated rank-two lattices Lambda_1,...,Lambda_K of minimum distance at least one (arbitrary orientations), and each endpoint of m selected oriented diameter pairs is within epsilon<=1/16 of at least one of these translates. Assign each endpoint a definite such grain and approximate lattice point. Partition the selected vectors by the ordered pair (i,j) of grain labels of their starting and ending sites, making at most K^2 classes. Consider a class of size M, and take successive oriented diameter vectors in THAT class, not in the full set of diameter directions.

For a short gap from v=p-q to w=r-s, both |r-p| and |s-q| are <=|w-v|<=L by section 1. Thus their approximating displacements a and b are elements of the respective untranslated lattices of lengths <=L+2epsilon<=L+1. The vector z=a-b differs from w-v by <=4epsilon. Since |w-v|>=1, |z|>=1-4epsilon>=3/4. The angle between z and w-v is at most 16epsilon: their scalar product is positive, the sine is at most 4epsilon/|z|<=16epsilon/3<=1/3, and arcsin x<=2x on this range. Unlike the single-lattice case, z need not belong to a separated lattice. We only need finitely many possibilities: the pair (a,b) has at most (25L^2)^2=625L^4 possibilities, by the disk count in each lattice, including zero. This bound is uniform in the relative orientations. For every possible nonzero z the starting tangent lies within L/(2D)+16epsilon of its direction. There are at most L+1+32epsilon D starting vectors in that arc. Therefore
    M <= 2*pi*D/L + 1250 L^5 + 20000 epsilon D L^4.     (2)
The argument counts each start at most once as a gap, but the upper bound over directions may overcount, which is harmless. It also holds for singleton and empty classes.

Take L=D^(1/6) when epsilon=0, and otherwise L=min(D^(1/6),epsilon^(-1/5)). Then 1/L<=D^(-1/6)+epsilon^(1/5), L^5/D<=D^(-1/6), and epsilon L^4<=epsilon^(1/5). Summing (2) over classes gives
    m/D <= K^2*(2*pi+21250)*(D^(-1/6)+epsilon^(1/5)).    (3)
For fixed K and epsilon tending to zero, this is o(1). There is no shared phase, common number field, independence, or uniform arithmetic height assumption.

## 4. Consequence for the ORIGINAL global optimizer

If A is an original triangle-free global diameter minimizer with n>=3, the verified original chord-count theorem supplies at least D unordered diameter pairs in a connected subset of A. Thus there are >=2D oriented original diameter vectors, independently of whether other sites have unit neighbors.

For fixed K, no unbounded sequence of such optimizers can have a positive linear fraction cD (c>0) of its oriented original diameter pairs with both endpoints within epsilon(D)=o(1) of K translated one-separated lattices, by (3). In particular, any theorem that forces all original diameter endpoints into a fixed number of increasingly accurate lattice grains would complete the eventual exact-triangle assertion. The same reasoning tolerates exceptional endpoints provided enough of the diameter pairs have both endpoints in the grains; a mere bound on the number of exceptional endpoints is not by itself a bound on incident chords.

This is a robustness extension of the previous exact lattice endpoint obstruction. It applies even to local approximations with different grain phases, if there are only boundedly many grains covering the requisite diameter endpoints. It does NOT follow from RHOMBIC-GRID-PHASE-ROUNDING.md, which controls interior grid patches, not original diameter endpoints, and does not bound the number of distinct local lattice phases. The unrestricted original nonunit matching is still not excluded. No claim of a new optimizer, exact triangle in A, native verification, or upstream proof is made.
