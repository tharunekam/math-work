# Global isoperimetric cubic budget for diameter stars

w57 generation 3, 2026-12-10 UTC. Written mathematics, not Lean-verified or independently reviewed. New use of genuine fixed-cardinality optimality: no bounded number of diameter-star centers can cover the original diameter graph as D tends to infinity. The statement applies directly to original coordinates, not just to a selected contact-minimal realization.

## Theorem

Let X be an original n-point one-separated global diameter minimizer of diameter D >= 1600. Let T be its diameter endpoints, d_p the original diameter degree of p in T, and beta_p the angular length of its exterior normal cone in conv(X). Then

    sum_{p in T} beta_p^3 <= 36 pi^3 / D,
    sum_{p in T} (d_p-1)^3 <= 36 pi^3 D^2.                 (1)

In particular max_p d_p <= 1+(36 pi^3)^(1/3) D^(2/3).

If X is triangle-free, the previously native-verified original diameter-chord lower bound (DIAMETER-COUNT.md) gives t >= D. Every vertex cover C of the ORIGINAL diameter graph satisfies

    |C| >= sqrt(D)/100,                                    (2)

and the original diameter graph has a matching of size at least sqrt(D)/200. These are diameter edges, NOT the distinct disjoint near-nonunit edges of the n/19 arithmetic theorem. No original unit triangle is inferred. The same cover/matching conclusion holds for any subset of original diameter edges of cardinality at least D (using degrees bounded by the original ones).

## 1. Area and perimeter via true optimality

Write H=conv(X), A=area(H), P=perimeter(H), and kappa=pi/(2 sqrt(3)). Averaging translated unit triangular lattices in a disk of diameter d gives mean lattice-site count kappa*d^2. If n<kappa D^2 then choose d<D with n<kappa*d^2; some translate supplies at least n sites, contradicting global optimality. (If the selected n sites have minimum distance strictly greater than one, uniformly scale down until it equals one.) Thus n>=kappa D^2. In particular H is nondegenerate for D>=1600: a collinear one-separated set has n<=D+1.

Use Oler's planar packing inequality n<=2A/sqrt(3)+P/2+1 (Folkman and Graham, Canad. Math. Bull. 12 (1969), 745ff, DOI 10.4153/CMB-1969-096-7, https://doi.org/10.4153/CMB-1969-096-7). Cauchy's perimeter formula and width <= D give P<=pi D. Hence

    A >= pi D^2/4 - pi sqrt(3) D/4 - sqrt(3)/2,
    Delta := P^2-4pi A <= pi^2 sqrt(3) D + 2pi sqrt(3) <= 2pi^2 D.

Also A>=pi(D/2-1)^2 for D>=1600 (subtract the right-hand side from the previous lower bound). These estimates hold for EVERY original optimizer, regardless of contact graph. Oler is a cited external theorem, not a new formalization.

## 2. Support-function derivative energy

Translate H by the unique vector eliminating the first sine and cosine coefficients of its support function h(theta)=max_{x in H} x dot (cos theta,sin theta). Translation changes h by exactly a first harmonic, so this is always possible. Write m=P/(2pi), g=h-m. Then g has zero mean and zero first harmonics. The support formulas for a polygon are

    P=integral_0^{2pi} h,
    A=(1/2) integral_0^{2pi} (h^2-(h')^2).

For completeness, h is continuous, piecewise smooth; inside a vertex's open normal cone h=p dot u and h''=-h. At an edge normal the derivative jumps upward by the edge length: as theta increases the maximizing vertex switches to the next one in CCW order, and their difference is the edge vector in direction u'. Thus h+h'' as a distribution is the atomic edge-length measure. Its mass gives P=integral h. The signed polygon area formula A=(1/2) sum_edge length(edge)*h(normal) gives the area identity after periodic integration by parts, valid even if the chosen origin is outside H. The same identities are invariant under translation.

Parseval for the periodic Lipschitz function g (or the second-harmonic Wirtinger inequality) gives integral g^2 <= (1/4) integral (g')^2 because only frequencies |j|>=2 occur. Substitution in the area identity yields

    Delta=2pi integral ((h')^2-g^2)
         >= (3pi/2) integral (h')^2,
    E:=integral (h')^2 <= 4pi D/3.                         (3)

In particular |g(theta)|<=sqrt(2pi E)<6 sqrt(D): choose a point where the continuous mean-zero g vanishes, integrate g' along an arc of length at most 2pi, and apply Cauchy-Schwarz. The usual isoperimetric inequality (also immediate from Delta>=0 above) gives m>=sqrt(A/pi)>=D/2-1. Therefore for D>=1600,

    h(theta)>= D/2-1-6 sqrt(D)>=D/3.

For the final comparison put s=sqrt(D)>=40, so s^2/6>= (40/6)s>=6s+1. Every vertex p of H has a supporting normal, hence |p|>=D/3 in these translated coordinates.

## 3. Normal cones and cubic cost

Every original diameter endpoint p is a vertex with a strictly maximizing normal: for a partner q and any other x in X,

    2(p-q) dot (x-p) <= -|x-p|^2 < 0

by |x-q|^2<=D^2. All partner normals (p-q)/D thus lie in its open normal cone. The normal cones of vertices partition the circle up to endpoints, each with length beta in (0,pi). On one cone h'=p dot u', so the contribution to E is at least

    |p|^2 * (beta-sin beta)/2
    >= |p|^2 beta^3/(3 pi^2)
    >= D^2 beta^3/(27 pi^2).

Indeed the integral of sin^2 over any interval of length beta is beta/2 minus (sin beta)/2 times a cosine, hence at least (beta-sin beta)/2. For 0<=s<=pi, 1-cos s=2 sin^2(s/2)>=2s^2/pi^2 by concavity of sin on [0,pi/2]. Integrate from 0 to beta to get beta-sin beta>=2 beta^3/(3pi^2). Sum over the disjoint cones of T and use (3): sum beta_p^3 <= 36 pi^3/D.

For d_p partners, the points (p-q) on the radius-D circle are one-separated. Order their directions inside the normal cone; each consecutive angular gap is >=1/D since chord <= D times arc angle. Hence (d_p-1)/D <= beta_p. Cubing and summing proves (1). This uses no triangle-free assumption and is stronger than the individual star bound by simultaneously controlling the costs of all centers.

## 4. Diameter cover and matching

Now assume triangle-free and use the prior native original chord count t>=D (the stronger written 1.47D bound is not needed). Let c=|C| for any vertex cover of the diameter graph, restricted to T. The incident degree sum counts each edge at least once, so Holder gives

    t <= sum_{p in C} d_p
      <= c + c^(2/3) (36 pi^3 D^2)^(1/3).

If c>=D/2, (2) is immediate. Otherwise t-c>=D/2, and raising the preceding inequality to the power 3/2 yields

    c >= (D/2)^(3/2)/(6 pi^(3/2) D)
      = sqrt(D)/(12 sqrt(2) pi^(3/2)) > sqrt(D)/100.

The numeric comparison follows for example from pi<22/7: square both sides to obtain 288*pi^3<10000. Endpoints of a maximal matching form a vertex cover, so the diameter matching size is >=sqrt(D)/200. A subset of at least D edges has the same estimate by restricting the cover to its endpoints and bounding their degrees above by original degrees.

The same argument bounds the maximum number of diameter edges incident to any c vertices by c+(36 pi^3)^(1/3)c^(2/3)D^(2/3). In particular any o(sqrt(D)) chosen centers meet o(D) of the diameter edges. This excludes concentration into any fixed set of star centers under genuine global optimality, unlike the earlier purely local non-star consequence.

## Scope and next step

The new theorem is a written consequence of standard Oler, support-function and Fourier identities and the prior native original chord lower bound. It does not verify any new Lean declaration. The area argument depends on global optimality and is not valid merely for local jammed rings. It does not prove an upper bound for the original near-nonunit matching. Seek a strict exchange using the growing diameter cover cost, or stronger simultaneous support and unit-contact constraints linking exterior angles to the protected-terminal and lattice-defect budgets. Do not assume that the matching of diameter edges has exact unit lengths or that a new minimizer transfers arbitrary coordinates to the original.
