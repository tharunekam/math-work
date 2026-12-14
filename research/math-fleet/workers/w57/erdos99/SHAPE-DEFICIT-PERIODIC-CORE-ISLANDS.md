# Shape-deficit-aware convex shielding with periodic defect islands

2026-12-14 UTC checkpoint, w57 generation-5 supporting branch, run w57-erdos99-20261205. Written mathematics; not independently reviewed or kernel verified. Inputs: CONVEX-BOUNDARY-EXCESS-PERIODIC-CORE.md, PERIODIC-MOTIF-DIAMETER-COMPARISON.md, PERIODIC-MOTIF-HOLE-PERIMETER-COMPARISON.md. The new point is to retain the actual isodiametric area deficit through erosion and through a periodic count, while allowing arbitrary populations in deep defect islands. No unrestricted exact triangle claim.

## 1. Area-sensitive periodic count

Let P be a nonempty one-separated periodic planar packing with period lattice L, covolume s, shortest period length lambda, transverse spacing h=s/lambda, M motif cosets and density rho=M/s <= rho_*=2/sqrt(3). Let C be a compact convex region with diameter <=d, d>=4, s<=d/4. Write Delta_C=pi*d^2/4-area(C)>=0. For any 0<theta<=1 there is an absolute constant C0 such that

  |P intersect C| <= rho*(pi*d^2/4-(1-theta)*Delta_C)
      + C0 theta^(-1/2)*(s+d^(2/3)*s^(2/3)+sqrt(d)*h^(3/2)).       (A)

Proof. For each motif coset let X be its sites in C. In the proof of the earlier periodic diameter count, let H=conv(X), with primitive directed side increments u_i and positive integer multiplicities g_i. Put S=sum_i |u_i|^3*g_i^3. The cubic deficit proof gives pi*d^2/4-area(H)>=c0*S/d, c0=11/144. Also area(H)<=area(C). Combining the two upper bounds on area(H) with coefficients theta and 1-theta in Pick's inequality gives

  |X| <= [(1-theta)*area(C)+theta*pi*d^2/4]/s + 1
            + sum_i (g_i/2-theta*c0*|u_i|^3*g_i^3/(d*s)).

For collinear X with at least two sites, interpret the endpoint segment as two oppositely oriented sides, with the same multiplicity: |X|<=1+g, and pi*d^2/4>=c0*2*length(H)^3/d holds since length(H)<=d and 2*c0<pi/4. Thus the same displayed bound applies, with distinct opposite primitive increments. Singletons and empty cosets satisfy the bound directly. This avoids an assumption of positive hull area for every motif.

Split sides at primitive norm T=(d*s)^(1/3). Long sides contribute at most pi*d/(2*T). For short sides, maximize x/2-a*x^3 over x>=0, with a=theta*c0*|u_i|^3/(d*s), giving 1/(3*sqrt(6*a)). The same reduced-basis row count and dyadic-shell summation in PERIODIC-MOTIF-DIAMETER-COMPARISON.md give sum_{0<|u|<T}|u|^(-3/2)<=C1*(sqrt(T)/s+lambda^(-3/2)). Hence the per-coset error is at most C2 theta^(-1/2)*(1+d^(2/3)*s^(-1/3)+sqrt(d*s)/lambda^(3/2)). Summing over M<=rho_* s proves (A). The area term is the same for every motif; no common coset hull or disjointness of these hulls is assumed.

## 2. Actual isodiametric deficit survives convex erosion

Let A be any original one-separated set of diameter D>=160 with nondegenerate convex hull K, perimeter P_K, and Delta=pi*D^2/4-area(K). For t in [0,1] with K_t nonempty, write d=D-2t. Convex erosion means K_t+B(0,t) subset K. Extending any pair by t in opposite directions proves diam(K_t)<=d; Brunn-Minkowski for the included Minkowski sum yields sqrt(area(K_t))<=sqrt(area(K))-sqrt(pi)*t (the right side is nonnegative because K contains a radius-t disk). Put R=D/2 and a=sqrt(area(K)/pi). Then R>=a>=t, so

  pi*d^2/4-area(K_t) >= pi*((R-t)^2-(a-t)^2)
    = Delta*(1-2t/(R+a)) >= (1-4t/D)*Delta >= (1-4/D)*Delta.   (B)

This identity needs no circularity or near-circularity. It applies even if the erosion has empty planar interior.

## 3. Combined boundary and deep-island comparison

List all original boundary sites including collinear sites; let b be their count, E=P_K-b>=0, Delta_P=pi*D-P_K. Fix 0<=eta<=1/4, define r=sqrt(1-(1+eta)^2/4), and let B be the total length of consecutive boundary segments longer than 1+eta. The previous shielding argument assigns fewer than 6B nonboundary original sites outside K_r (none when B=0). If K_r is empty then n<=b+6B, and no periodic count is necessary; assume otherwise.

Allow arbitrary compact convex defect islands U_j subset K_r, j=1,...,m, with positive area and pairwise disjoint interiors. Put V=sum area(U_j), L_U=sum perimeter(U_j). Outside their closed union, all but q original deep sites admit representatives within eps in P, with 0<=eps<=1/4. Inside the islands their population and coordinates are completely unrestricted. Assume s<=d/4 where t=r-eps>0 and d=D-2t. Each representative lies in C=K_t, since K_r+B(0,eps) subset K_t, and they are distinct by separation and 2eps<1. Let c bound the distance of any point in a centered fundamental cell of L from its center. 

The representative set avoids each open core W_j={x in U_j: dist(x,R^2 minus U_j)>eps}. These cores are pairwise disjoint and contained in C. The same centered-cell argument as in PERIODIC-MOTIF-HOLE-PERIMETER-COMPARISON.md yields |P intersect W_j| >= rho*(area(U_j)-(eps+c)*perimeter(U_j)). Explicitly the deeper open core at depth eps+c is covered by fundamental cells with centers in W_j, for each motif coset separately. The area of that deeper core is >=area(U_j)-(eps+c)*perimeter(U_j) by integration of monotone convex inner perimeters. Oler bounds the original island sites, assigned once if a site is in two islands, by rho_* V+L_U/2+m. Subtract the W_j counts from (A), apply (B), add the island, boundary, collar and exceptional counts:

  n <= b+6B+q + rho*pi*d^2/4
       -rho*(1-theta)*(1-4/D)*Delta
       +(rho_*-rho)*V + (1/2+rho*(eps+c))*L_U+m + R_theta,       (C)

where R_theta=C0 theta^(-1/2)*(s+d^(2/3)*s^(2/3)+sqrt(d)*h^(3/2)).
No site or representative is counted twice. In particular V<=area(K_r)<=pi*d^2/4, so the density-deficit saving remains nonnegative.

Let kappa=pi/(2 sqrt(3)). As before r>=sqrt(3)/2-eta/2, and d<=D-sqrt(3)+eta+2eps; expanding the square, using b=P_K-E, gives from (C)

  n <= kappa D^2 + 2*kappa*(eta+2eps)*D + 6B + q + 3*kappa
       + R_theta + (1/2+rho*(eps+c))*L_U + m
       - Delta_P - E
       - rho*(1-theta)*(1-4/D)*Delta
       - (rho_*-rho)*(pi*d^2/4-V).                             (D)

If E/D<=1/16 and the labeling/island hypotheses hold for eta=sqrt(E/D) (eta=0 for E=0), the previous bad-length charging gives 2*kappa*eta*D+6B<=10 sqrt(DE). This yields the earlier convex-boundary theorem with both the additional shape saving and island-perimeter allowance. The island allowance is not a bound on the number of exceptional sites.

## 4. Consequence of genuine global optimality

Use the prior external positive disk surplus (Jeong, Dec 3 2026, Theorem 1 eq. (8), gamma=73/10000) only as quoted in GLOBAL-COMPARISON.md: for D>400000, an original global optimizer has n>=1+kappa D^2+gamma D, by strictly smaller-diameter disk competitors and the integer cardinality bound.

Thus (D) imposes, for the chosen eta,

  1+gamma D+Delta_P+E+rho*(1-theta)*(1-4/D)*Delta
      +(rho_*-rho)*(pi*d^2/4-V)
  <= 10 sqrt(DE)+4*kappa eps D+q+3*kappa+R_theta
       +(1/2+rho*(eps+c))*L_U+m.                             (E)

All terms on the left after gamma D are nonnegative. In an unbounded sequence with two independent periods of lengths <=H=o(D^(1/4)), eps=o(1), q+m=o(D), H L_U=o(D), and E=o(D), choose theta=1/2. Then c<=H, s<=H^2, h<=H and R_theta=o(D). Inequality (E) is impossible. This excludes coherent periodic deep cores with sublinear weighted defect perimeter even when the exceptional population is quadratic or superlinear in D (subject to the perimeter condition). More precisely the perimeter condition can permit populations of order D^(2alpha) for fixed 1/2<alpha<1 in a disk with bounded H. No assumption about the density inside that disk is made.

Even if E/D is positive, (E) can contradict optimality when shape and/or reference density deficit exhaust the boundary cost. A finite sufficient condition for true shortening is that the RHS of (E) be strictly less than its LHS minus 1, for D>400000; then n<kappa D^2+gamma D and continuity of this polynomial permits some z<D, z>=400000, whose disk construction has at least n sites. Retain n and normalize to attained separation one. This is a competitor of smaller diameter, not a new minimizer or a triangle transfer.

If periods are uniformly bounded and the other terms are as stated, theta may instead tend to zero slowly (e.g. D^(-1/12)), retaining asymptotically the full original area deficit while R_theta=o(D). In particular the geometry cost cannot be hidden by counting separate motif cosets using their individually enclosing disks.

## 5. Scope and remaining obligation

These are conditional inequalities for original configurations. The original near-unit triangle and high-denominator matching results still do not supply the required periodic reference, defect perimeter control or shell excess control. The root remains open. The proof uses the earlier written periodic count and shielding lemma, standard Pick, Oler, Brunn-Minkowski, Thue and the quoted external disk surplus; no new Lean verification or independent review is claimed. The scalar area-deficit identity is elementary and separable from the geometric proof.
