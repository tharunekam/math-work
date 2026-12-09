# Two concentric regular rings: explicit zigzag replacement retaining the core

December 7 UTC, w57 generation 2. Written mathematics, no Lean verification asserted. This improves THREE-CONCENTRIC-RINGS.md: two complete distinct regular unit-side concentric rings suffice, with no extra order-gap hypothesis. No Oler inequality, density estimate, or lattice assumptions on the core are used. The competitor retains all original core positions before optional normalization.

## Statement

Let A be a finite planar one-separated set containing two complete concentric regular polygons of side one, of orders m>l and radii R>u, with m odd, R>=1000, R-u<=1.5, and the outer polygon's diameter equal to D=diam(A). Then there is a one-separated set of exactly |A| points of diameter at most 2R-0.04 < D-0.039. After dividing all positions by its attained minimum separation (if greater than one), it is an admissible competitor with minimum separation exactly one. Thus no such A is a global optimizer. This covers the formerly unresolved order gaps seven and eight in the two-ring comparison. It also applies to configurations with unit triangles, and does not impose regularity of the inner core.

## Confinement and order gap

For x>=40 set f(x)=1/(2 sin(pi/x)). The derivative estimate .158<f'(x)<.16 follows from the sine and cosine inequalities as in THREE-CONCENTRIC-RINGS.md. Since f(j)<=j/4, u>=998.5 ensures both orders exceed 40. If R-u<1, then m-l<8, so gcd(m,l)<=7. The angular differences of the two regular vertex sets form a translated grid with step 2pi/lcm(m,l). Thus some cross pair has squared distance <=(R-u)^2+49pi^2/(256Ru), using ml>=16Ru and 2(1-cos t)<=t^2. By one-separation, R-u>.99. If the gap is already >=1 this conclusion also holds. The derivative upper bound now forces m-l>=7, and the lower bound gives R-u>1.106.

All of A lies in the radius-R disk: for r>R, the outer vertex nearest the opposite ray has angular error <=pi/m, giving squared distance >=r^2+R^2+2rR cos(pi/m)>2R^2(1+cos(pi/m))=D^2. Here m odd is used for the last equality.

For a ring of radius v (equal to R or u) and order j, any point at radius r has a ring vertex at squared distance at most
  (r-v)^2 + (r/v)/(4 cos(pi/(2j))^2).
This follows from angular error <=pi/j and 2v sin(pi/j)=1. For r<=v+1.5 and v>=998.5, the second summand is <.29; hence any site not belonging to the ring has |r-v|>.84. No extra site lies between the two rings, since their radial gap is <=1.5<1.68. No extra site lies on either ring radius. For r<=u the second summand is <1/(4*.995), forcing u-r>.86. Consequently the core C=A minus the two full vertex sets lies entirely at radii r<R-1.966. In particular it lies in the radius-(R-1.95) disk. This argument makes no claim about contacts or density in C.

## Explicit replacement

Let k=m-1, an even integer. On the radius-s circle, s=R-.02, put k evenly spaced vertices
  P_j=s*(cos(2pi*j/k),sin(2pi*j/k)), j=0,...,k-1.
Between their angular rays put k additional sites
  Q_j=r_j*(cos(2pi*(j+1/2)/k),sin(2pi*(j+1/2)/k)),
where r_j=R-.89 for even j and R-.95 for odd j. Alternation is cyclic because k is even. Both rows have radii <=s. All the following estimates hold uniformly for R>=1000.

1. Outer-outer: the adjacent chord is 2s sin(pi/k)>1, since f(m)-f(k)>.158>.02. This is the shortest chord of the regular outer row.

2. Inner-inner adjacent: the angular gap is 2pi/k and the radial difference is .06. Their squared separation is
  (.06)^2 + 4 r_j r_(j+1) sin(pi/k)^2
  >= .0036 + (1-.95/R)^2
  >= .0036 + .99905^2 > 1.
We used sin(pi/k)>sin(pi/m)=1/(2R). For nonadjacent indices the smallest angular separation modulo 2pi is at least 4pi/k and at most pi. Since k>=3999 and 2 cos(pi/k)>1.9, their distance is at least 2(R-.95) sin(2pi/k)>1.9(1-.95/R)>1. This also covers same-parity neighbors in the alternating row.

3. Outer-inner: the absolute angular separation modulo 2pi is at least pi/k. The radial gap is at least .87. Since sin(pi/(2k))>=sin(pi/k)/2>1/(4R), the squared separation is at least
  .87^2 + 4(R-.95)^2 sin(pi/(2k))^2
  > .7569 + (1-.95/R)^2/4
  >= .7569+.99905^2/4 > 1.

4. Core compatibility: all new radii are >=R-.95, and each retained site has radius <=R-1.95. Reverse triangle inequality gives distance >=1 from every new site. Core-core distances are unchanged.

The alternating row avoids the arithmetic-grid obstruction for two regular unit-side shells: its neighboring radial differences supply extra squared length, so both new rows can have the same even order. The original rows use m+l<=2m-7 sites. The replacement uses 2k=2m-2, at least five more. Choose exactly m+l of the new sites, retaining the full original C. All points of the resulting set are inside radius s, and it has exactly |A| sites. Its diameter is at most 2s=2R-.04. From 4R^2-D^2=4R^2 sin(pi/(2m))^2<=1, we have 2R-D<=1/(2R)<=.0005. Thus its diameter is strictly less than D-.039. Scaling by the attained minimum separation, if necessary, does not increase diameter.

## A more general sufficient condition and limits

The same explicit replacement excludes any one-separated configuration of full diameter D>2R-.039, enclosed in radius R, split into an arbitrary core in radius R-1.95 and at most 2(m-1) other sites, where m is an odd integer with R=f(m)>=1000. In that statement the outer and inner regular polygons are unnecessary. The explicit competitors are useful because they require no asymptotic packing theorem or assumptions on core contacts, and do not rely on an excess capacity in the deep interior. The one-regular-ring case with no further clearance, or an arbitrary original optimizer, does not satisfy these hypotheses by any known argument. In particular the near-unit matching obstruction does not imply this radial clearance. The unrestricted exact-triangle target remains open. No checker receipt or root submission is claimed.
