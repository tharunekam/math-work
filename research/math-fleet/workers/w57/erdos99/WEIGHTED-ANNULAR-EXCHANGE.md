# Weighted annular zigzag exchange at fixed cardinality

December 7 UTC, w57 generation 2. Written mathematical lemma, not a Lean receipt. This strengthens ONE-RING-THIN-ZIGZAG.md by allowing shallow core sites to remain when they do not conflict with the replacement, and allowing a positive linear number of shallow sites to be removed. The use of random phase is an exact finite averaging argument, not an asymptotic packing estimate.

## 1. Variable-capacity shell

Let R>=1000, s=R-1/R, and r=R-a with 1/R<a<1. Let k=2l>=4 be an even integer satisfying

    4sr sin(pi/k)^2 + (s-r)^2 >= 1,
    2r sin(2pi/k) >= 1.

Place k trial sites with angles 2pi*j/k, j=0,...,k-1, alternating radii s and r. Consecutive sites have squared separation given by the left side of the first inequality. Nonconsecutive sites have smaller angular separation in [4pi/k,pi], and radii at least r, so their distance is at least the left side of the second inequality. Thus the shell is one-separated, lies in radius s, and remains so under any common rotation. One can take the largest even k bounded above by both

    pi / arcsin(sqrt(1-(s-r)^2)/(2sqrt(sr))),
    2pi / arcsin(1/(2r)).

Indeed pi/k and 2pi/k are in [0,pi/2], where sine is increasing. The arguments of arcsin are in (0,1). For each fixed a in (0,1), this choice has
    k/(2pi R) -> min(1/sqrt(1-a^2),2)
as R tends to infinity, using arcsin(t)/t -> 1 at zero. In particular the capacity exceeds that of a regular unit-side outer ring by a positive fraction, even for a single alternating row, provided sufficient clearance is available.

## 2. Exact rotation-averaged deletion cost

Let A be any finite one-separated plane set in the radius-R disk, with D=diam(A)>2s. Choose an arbitrary subset B of A containing all sites of radius >s; all other original sites are candidates for retention. For a candidate of radius rho, and a trial radius v in {r,s}, define

    alpha_v(rho) = 0                           if |rho-v|>=1,
    alpha_v(rho) = 2 arcsin(sqrt(1-(rho-v)^2)/(2sqrt(rho v))) otherwise.

The second case implies rho>0 and rho+v>1 since v>=999. The radicand lies in (0,1); the formula follows from the law of cosines. A trial at radius v conflicts with the candidate (distance strictly less than one) exactly when the absolute angular difference modulo 2pi is <alpha_v(rho). Tangencies are not conflicts.

Rotate the entire shell through a uniformly chosen phase. Each of its two radius classes has l equally spaced angles, and their angular phases differ by pi/l. On the phase circle of circumference L=2pi/l, the forbidden intervals for the candidate have half-widths alpha_s and alpha_r and antipodal centers. Their union has length min(L,2alpha_s+2alpha_r): if both half-widths are less than L/2, the intervals are disjoint up to endpoints when the sum is <=L/2 and cover the circle when the sum is >=L/2; if either half-width is >=L/2 that interval alone covers the circle up to endpoints. This also holds for zero half-width intervals. Thus the exact probability that this candidate conflicts with at least one trial is

    p(rho) = min(1, l*(alpha_s(rho)+alpha_r(rho))/pi).

By linearity of finite expectation, some rotation conflicts with at most sum_{x in A minus B} p(|x|) candidates. (The count takes only finitely many integer values.) Delete B and those conflicting candidates, and insert the full trial shell. Distances between retained sites are unchanged, between retained and trial sites are >=1 by construction, and between trials are >=1 by section 1. There are no coincidences. If

    |B| + sum_{x in A minus B} p(|x|) <= k,

the resulting configuration has at least |A| sites. Retain all surviving old sites and as many trial sites as needed for exactly |A| sites. All are in radius s, so the diameter is <=2R-2/R < D. If necessary normalize the attained minimum distance to one, which cannot increase diameter. This is a strict same-cardinality comparison, not a change to the statement of the optimizer conjecture. In particular every global optimizer under these enclosure/diameter conditions must violate this weighted inequality for every permitted shell and B.

The earlier unweighted criterion is recovered by bounding p by 1 for all candidate sites at radii >r-1 and by 0 for those at radii <=r-1. The exact weights can be substantially smaller than that bound when a site barely reaches the forbidden annulus.

## 3. Explicit numerical corollary for one regular odd ring

Suppose A contains a full regular odd unit-side ring of order m and radius R>=1000 which realizes the entire diameter D. As proved in ONE-RING-THIN-ZIGZAG.md, A is in radius R, D>=2R-1/(2R), and
    m=floor(pi/arcsin(1/(2R))) >=4R-1, m<=2pi R.
Moreover every nonring site has radius <=R-.86: its nearest ring vertex has squared distance at most (R-rho)^2+(rho/R)/(4cos(pi/(2m))^2); if R-.86<rho<=R this is <.86^2+.251<1. The cosine estimate holds since m>=3999. Thus all nonring sites are in radius s. Use B equal to the m ring sites.

Take a=1/2, s=R-1/R, r=R-.5, l=floor(1.14 pi R), k=2l. Then k>=4, pi/k<.001, sin(pi/k)>=.999*pi/k and cos(pi/k)>=.999. In particular
    2r sin(pi/k) >= .999*.9995/1.14 > .875,
    (s-r)^2 >= .499^2.
The adjacent squared distance is greater than .875^2+.499^2=1.014626>1. The nonadjacent distance is greater than 2*.875*.999>1. The trial shell conditions follow. Also
    k-m >= 1.14*m-2-m = .14*m-2 >= .139*m
since m>=3999.

Let q0 count nonring sites of radius >R-1.49 and q1 count those of radius in (R-1.5,R-1.49]. The remaining nonring sites cannot conflict with either row, since their radial gap from each trial radius is at least one. For the q1 sites, alpha_s=0, |rho-r|>=.99, rho>=R-1.5 and hence
    alpha_r <= 2 arcsin(.142/(2(R-1.5)))
            <= 1.001*.142/(R-1.5).
The last estimate uses derivative <=1.001 on [0,.001]. Consequently p(rho)<=1.14*1.001*.142*R/(R-1.5)<.164. For q0 use p<=1. The weighted criterion excludes the configuration whenever

    q0 + .164*q1 <= .139*m.

In particular it excludes a single odd ring with up to .139*m nonring sites at radii >R-1.5, without any assumptions on the core other than one-separation. This genuinely allows sites arbitrarily close to the original ring, unlike the prior requirement of an empty band above radius R-1-5/R. The guaranteed strict diameter saving before normalization is at least 3/(2R).

## 4. Scope and obstruction

The exact averaging proof is independent of lattice support, density, contact count, and triangle-freeness. It is a conditional global improvement and a necessary radial population/weighted obstruction for a global optimizer; it does NOT establish the existence of any suitable enclosing disk, or force the weighted inequality for unrestricted optimizers. Dense annular interiors can make the expected deletion cost exceed the extra shell capacity. The n/14 near-unit matching and arithmetic obstruction do not control these radial weights. A next step is to use the original skeleton's incidence geometry or a multirow exchange to bound the true deletion cost, rather than assuming a nearly empty band. The unrestricted universal exact triangle statement remains open. No new native Lean check is asserted.
