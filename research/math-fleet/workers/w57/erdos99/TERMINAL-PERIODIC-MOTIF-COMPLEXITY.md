# Terminal complexity obstruction for variable periodic motifs

2026-12-11 UTC, w57 generation 3. Written argument; not independently reviewed or Lean-formalized. This is a stronger consequence for triangle-free ORIGINAL optimizers than QUANTITATIVE-POLYCRYSTAL-RESONANCE.md when the entire original configuration is covered up to o(D) exceptions. It requires no straight cuts, disk approximation, external disk-surplus theorem, or common reference phase.

## 1. Displacement spectrum of a periodic reference

Let P be a one-separated periodic packing with rank-two period lattice Lambda and M motif points modulo Lambda. For L>=1, consider its finite nonzero displacement set Z(L) = (P-P) intersect {0<|z|<=L+1}. Choose exactly one starting representative a of each motif coset. Every displacement p'-p can be written p''-a with p'' in P, by subtracting the common period p-a. For each fixed a, P-a is one-separated and contains zero. Disjoint open half-unit disks show that it has at most (2L+3)^2 <=25 L^2 points of norm <=L+1. Its nonzero points have norm >=1. As in ROBUST-DIAMETER-GRAIN-OBSTRUCTION.md, dyadic annuli 2^j <= |z| < 2^(j+1) have at most 25*4^j points, so the sum of inverse norms through j=floor(log2(L+1)) is less than 50(L+1)<=100 L. Union over the M starting representatives (overcounts only help) proves

    |Z(L)| <=25 M L^2,
    sum_{z in Z(L)} 1/|z| <=100 M L.               (1)

If P has two independent periods of lengths <=H, their span over Z is a period sublattice of area <=H^2. Take its fundamental half-open parallelogram. In its flat torus the M centers have disjoint open radius-1/2 disks: separation in P handles different centers and every nonzero period has norm >=1, because P is nonempty. Comparing areas gives M<=4H^2/pi. This weaker elementary bound is sufficient; no Thue density theorem is used.

## 2. General terminal displacement bound

Let A be one-separated of diameter D>=1. A terminal is an original site p having a partner q at distance D. Let g good terminals be assigned to K nonempty reference classes P_i (one-separated, not necessarily periodic), with assigned approximating point within 0<=eps<=1/16. For each p choose one diameter partner arbitrarily, write v(p)=p-q. The exposing inequality v(p) dot (x-p)<=-|x-p|^2/2 for x !=p, and the crossed diameter midpoint identity |p-r|<=|v(p)-v(r)|, are proved in ONE-SIDED-TERMINAL-GRAIN-COUNT.md. Thus v's are distinct and 1-separated on the radius-D circle. Order the v's cyclically separately in each class.

For a class with at least two choices, discard gaps of angle >=pi (at most two) and gaps with |r-p|>L (at most 2*pi*D/L since each circular arc length exceeds L). For a surviving gap unwrap its start direction phi and end phi+alpha, 0<alpha<pi. The exposing inequalities at the two distinct terminals imply that d=r-p has direction in the open tangent interval (phi+pi/2,phi+pi/2+alpha). All these intervals in the class have disjoint interiors. The reference displacement z differs from d by at most 2eps, is nonzero, has norm >=1, and belongs to Z_i(L). Its direction differs from d by at most 4eps/|z| (positive dot product, sine <=2eps/|z|, arcsin t<=2t for t<=1/2).

For fixed z, the corresponding tangent intervals intersect the closed arc about arg z of half-width 4eps/|z|. At most two intervals whose starting tangent is outside the arc can intersect it (one for each endpoint); starts inside number at most 1+8eps D/|z| by separation of the original v's. Thus at most 3+8eps D/|z| gaps use z, with this deliberately conservative bound also valid for eps=0. A singleton class is covered by the discard constant 2. For arbitrary reference classes with finite displacement spectra this proves

    g <= K(2+2*pi*D/L)
         + 3 sum_i |Z_i(L)|
         + 8 eps D sum_i sum_{z in Z_i(L)} 1/|z|.       (2)

In the periodic case write M=sum_i M_i for the TOTAL motif count, so M>=K. Substitution of (1) gives

    g <= K(2+2*pi*D/L) + 75 M L^2 + 800 M eps D L.       (3)

Importantly the long-arc budget is charged per packing, not per motif pair or even per coset. This also handles unrelated period lattices, translations and orientations, and arbitrarily interleaved classes on the hull. The partner of a good terminal need not be good.

## 3. Consequence for original global optimizers

By the original chord-count theorem in DIAMETER-COUNT.md (native receipt recorded in worker STATE), a triangle-free original optimizer has at least D unordered original diameter edges. The cyclic start/end contiguity argument in DIAMETER-GRAIN-EXCEPTION-BUDGET.md bounds the number of unordered diameter edges by the number T of distinct terminal sites: every cyclic transition of distinct oriented pairs changes an endpoint, and each endpoint changes at most once in each of the two cyclic label lists. Therefore T>=D. Let b=T-g be the exceptional terminal count. For any 1<=L<=D, (3) gives

    b/D >= 1 - 2K/D - 2*pi*K/L - 75 M L^2/D - 800 M eps L.   (4)

For fixed K and M=o(D), M eps=o(1), choose L=min((D/M)^(1/3),(M eps)^(-1/2)), omitting the second term when eps=0. Eventually L>=1 and L<=D; then L tends to infinity, M L^2/D<=(M/D)^(1/3), and M eps L<=sqrt(M eps). Hence g=o(D), liminf b/D>=1. In particular for fixed K with two independent periods of lengths <=H, the conditions H=o(sqrt(D)), H^2 eps=o(1) suffice. If all but o(D) ORIGINAL sites are represented, then b=o(D), a contradiction.

This gives a conditional exact-original-triangle result throughout the previous bounded-period finite-polycrystal regime, even for resonant interfaces. The earlier resonance comparison concerned arbitrary global optimizers; here the triangle-free hypothesis and original chord-count theorem are essential. This is not a new unrestricted solution and does not establish the reference hypotheses from the near-unit matching. For example, it gives no contradiction if the whole boundary is exceptional, or the motif count or approximation error violates the stated rates.

## 4. Independent aggregate-error variant

For arbitrary assigned terminal errors e_p>=0, let S=sum_{good p} e_p. For any 0<eps<=1/16, discard at most S/eps terminals with e_p>eps and apply (2) to the others. Thus the same right-hand side plus S/eps bounds the original good terminal count (use the original reference classes, allowing empty ones). In particular for bounded K,M and S=o(D), choose eps=min(1/16,sqrt(S/D)) when S>0; if S=0 use eps=0 and no discards. The discarded count is o(D) and (3) is o(D) with the preceding choice of L. Thus uniform error control is unnecessary; total positional error o(D) on assigned original terminals suffices. For growing M the sufficient condition is M S/D=o(1), using eps=sqrt(S/(D M)) eventually, so both S/(eps D) and M eps tend to zero.

All proofs above are in ordinary mathematics and use the previously proved original diameter count only for the optimizer corollary. No formal verification of (1)-(4), independent review, root proof, or publication claim is made.
