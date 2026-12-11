# Cubic boundary-chord budget and fixed-width strip terminal bound

2026-12-11 UTC; w57 generation 3. Written mathematics only, not an independent review or a Lean acceptance. Applies to ORIGINAL global optimizers, without a single-cage or contact-core assumption.

Let A be a finite planar one-separated global diameter minimizer, D its diameter, K=conv(A) with nonempty interior, P its perimeter, a its area, delta=sqrt(3)/2. Define I(K)=P^2/(4 pi)-a. The usual triangular-lattice translation average in a disk of radius r<D/2 is pi r^2/delta. If this were >= n=|A|, some translate would supply n separated sites in a disk of smaller diameter (rescale down until min distance one if necessary). Letting r tend to D/2 yields n>=pi D^2/(4 delta). Oler's inequality n<=a/delta+P/2+1 and Cauchy's width formula P<=pi D consequently give
    0<=I(K)<=delta*(pi D/2+1)=:B(D).
Reference for Oler: Folkman and Graham, Canadian Math. Bulletin 12 (1969), 745-752, DOI 10.4153/CMB-1969-096-7. The rest of the argument is elementary isoperimetric geometry.

## 1. Simultaneous cubic edge budget for an arbitrary convex polygon

For any nondegenerate convex polygon Q, with perimeter p, area q, and edge lengths l_i (collinear subdivisions allowed), put S=sum l_i^3. Each l_i<=p/2 by the triangle inequality, so S<=p^3/4.

On the exterior side of each edge, replace the segment of length l by the parabolic arc (t,c*t*(l-t)), 0<=t<=l, in local outward normal coordinates, with c=pi/p. The caps for different edges have disjoint interiors: every point strictly in the normal strip over a relative-interior edge point has that point as its unique closest point of Q. The arcs only join at consecutive polygon vertices. Thus the resulting simple piecewise smooth closed curve encloses area q+c*S/6. Its length is at most p+c^2*S/6, since sqrt(1+x^2)<=1+x^2/2 and integral_0^l (l-2t)^2 dt=l^3/3. Apply the planar isoperimetric inequality, which does NOT require the new curve to be convex:
    q+c*S/6 <= (p+c^2*S/6)^2/(4*pi).
Expanding with c=pi/p,
    I(Q) >= pi*S/(12*p) - pi^3*S^2/(144*p^4)
          = pi*S/(12*p)*(1-pi^2*S/(12*p^3))
          >= pi*S/(12*p)*(1-pi^2/48)
          >= pi*S/(16*p).
Here pi^2<12 suffices. Therefore
    S <= (16*p/pi)*I(Q).
Applied to K, this bounds the sum of cubes of all original hull edge lengths by 16 D B(D)=O(D^2). The same bound applies to any collection of mutually interior-disjoint original hull edges, even with collinear subdivisions. It is a perimeter-deficit budget, not a claim of a lower bound on unit-contact angular excess.

## 2. Chord replacement of shallow boundary arcs

Take two distinct boundary points x,y and one boundary subarc Gamma joining them, whose entire image lies in a strip of width h>=0 (any direction). Write L=|x-y|. Replacing Gamma by its chord yields a convex polygon Q on the complementary side, provided the complement has positive area. The removed cap is contained in the strip since it is the convex hull of Gamma, and has area at most h D (its projection length along the strip is at most D). We have p<=P and q>=a-hD, so I(Q)<=I(K)+hD. The chord is a boundary edge, possibly a subedge of a longer collinear edge. From part 1,
    L^3 <= 16 D (B(D)+hD).
If Gamma is collinear and has zero cap area, take Q=K and count the chord as a subdivided edge. If the complementary polygon degenerates, then all of K is the cap in the strip, so a<=hD. Thus whenever a>hD the estimate applies to every pair of distinct points on any connected strip subarc. This includes h=0 and actual supporting faces. More generally, for finitely many disjoint cap interiors with disjoint boundary subarcs whose simultaneous truncation leaves positive area and retains the respective chords, sum L_j^3 <= 16D*(B(D)+sum h_j D), by applying part 1 to the resulting convex polygon.

## 3. Count original diameter terminals in any fixed-width strip

Suppose a>hD. The boundary intersection with a closed strip of width h is a union of at most two connected arcs (possibly degenerate): the intersection of the convex boundary with each of the two closed halfplanes is a connected circular arc, empty, or the entire boundary. Their intersection has at most two components. The entire boundary cannot be contained in the strip. Put T=[16D*(B(D)+hD)]^(1/3). By part 2, each component has Euclidean diameter <=T. Its points have longitudinal coordinate range <=T and transverse range <=h. For any collection of k>=2 distinct original sites on the component, in boundary order, the consecutive distance sum is >=k-1. It is <= the perimeter of their convex hull (collinear case: twice their segment length), which is <=2(T+h) by the perimeter monotonicity of convex sets inside their bounding rectangle. Hence k<=1+2(T+h), also for k=0,1. Every original diameter terminal is on the convex boundary: an interior point cannot maximize distance from its diametral partner. Thus the entire strip has at most
    N_terminal <= 2+4h+4[16D*(delta*(pi D/2+1)+hD)]^(1/3)
original diameter terminals. The formula also bounds all original hull sites in the strip, not just terminals. For fixed h and D tending to infinity, a>hD follows from the first area estimate. In particular N_terminal=O_h(D^(2/3)), uniformly in strip location and orientation. For h=o(D), the bound is o(D) provided a>hD, which holds eventually. A union of J fixed-width strips meets O_h(J D^(2/3)) terminals; for J=o(D^(1/3)) the total is o(D).

## 4. Application and precise limitation

The preceding cage-fan near-crossing argument conditionally extracts an original unit-contact chain of length Omega(D) in a width-five strip. Regardless of whether this chain lies in the actual minimal harmonic core or an occupied defect cage, the result here shows only O(D^(2/3)) of its sites can be original diameter terminals. In particular a positive-density-in-length population of original diameter terminals cannot lie along that chain. This is an obstruction to a replacement argument that tries to remove linearly many original diameter constraints by deleting only a fixed number of thin straight-side strips. It also excludes an original near-grid patch with a macroscopic side consisting entirely of original hull sites. It does NOT exclude a nearly flat INTERNAL cage boundary or a macroscopic grid in the interior. No exact triangle conclusion or strict competitor for arbitrary optimizers follows. The remaining task is to connect this original hull obstruction to the track endpoint distribution, or to develop a compatible patch/exterior deformation. The unrestricted root remains open.
