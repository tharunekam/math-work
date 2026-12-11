# Distributed block-coupled nonassociate transport (research only)

Extends FOUR-AXIS.md. Keep C=c+i, D=1+ib, H=c^2+1, E=b^2+1 squarefree coprime, b divisible by 2H, Q=HE, t=c/2, all orientation words. For any w=(u,v), z=Ew set alpha=E(cu+v), beta=E(cv-u). The scalar pair
    x=2alpha+2b beta-b,   y=2alpha-2b beta+b
on U=CD and V=C conj(D) gives actual normalized residuals
    (alpha+b(beta-1),1-beta+b alpha),
    (alpha-b(beta-1),1-beta-b alpha).
Their norms are exactly equal by expansion. For alpha != 0, 1-beta != 0, b>1 and alpha != +/- (1-beta), the two residuals belong to different dihedral orbits: same-order absolute coordinate equality would force 4 alpha b (1-beta)=0; swapped-order equality of the first coordinates gives alpha=1-beta or alpha=-(1-beta), by factoring a difference of squares. Here alpha,beta divisible by E>1, so 1-beta != 0 and neither equality alpha=+/- (1-beta) can hold. This is an actual nonassociate norm identity, not a residue condition.

## Many distinct pin centers in one balanced configuration

The common H scalar constraint is 2(cu+v)=c mod H, and the two E scalar constraints are x=-b, y=b mod E. Choose
    w_ij=(i+cj, t-ci+j),     1<=i,j<=M.
Then alpha/E=t+Hj, beta/E=ct-Hi, so all scalar constraints and even parity hold. At each p|H, N(w_ij)=u^2+(t-cu)^2=u-1/4 mod p, using c^2=-1, 2ct=-1 and t^2=-1/4. Thus one i residue per p is forbidden for each fixed j. Retain every w with gcd(N(w),H)=1, or any subset. These pins have exact rational support E with zero one-sided mass. They are distinct with positive first coordinate; their reflections have negative first coordinate, also clean. The special w_00=(0,t) is also clean and reflection-fixed.

Differences between x_ij and x_i'j' are 2Q*(j-j'-b(i-i')), and between y values are 2Q*(j-j'+b(i-i')). For M<b these maps are injective, including (0,0). Use J eligible positive-index centers plus the special center. On the two designated words use J+1 corresponding x/y scalars and three centered consecutive scalars of step 2Q; include negatives on complementary words. For fixed H,M and b sufficiently large, no designated scalar overlaps the three central ones, since beta/E=ct-Hi is nonzero with absolute value at least (H-1)/2, and |x|/Q,|y|/Q tend to infinity. Other words have equal quota L=J+4, with consecutive admissible schedules mirrored in complementary words. Thus n=L*2^r per color.

Include z0, both reflected copies of each of J selected pins, and z=2Hi. Fill the remaining (even) number of B slots with 2H(+/-j+i*j^2) with gcd(j^2+j^4,E)=1 as in FOUR-AXIS.md. All fillers have exact support H. Disjointness, normalized gcd one (three consecutive scalars, parity, both supports), and reflection symmetry hold exactly. Each selected positive-real pin has one two-axis nonassociate label; its reflection gives the paired conjugate-axis label. z0 has the four-axis collision. These J+1 identifications are between distinct edge reflection-orbits and are edge-disjoint across the pin pairs. Therefore the COMPLETE attained palette satisfies
    K_palette <= n^2/2 - (J+1).
All points, including all filler mixed pairs, are included. The number of designated pins is 2J+1, not just one.

## Unbounded J and subperiod radius

Take M=floor(sqrt(c)/2). For each j, inclusion-exclusion on the one forbidden residue per prime gives at least M*prod_{p|H}(1-1/p)-2^omega(H) eligible i values. Since H is a product of distinct primes, H grows faster than every fixed exponential in omega(H) if omega(H) grows; if it is bounded and H grows the assertion is immediate. Thus M*(4/5)^omega(H)/2^omega(H) tends to infinity as H tends to infinity. There are unboundedly many eligible centers J (even every row has growing count), and we can use them all. For fixed H,M,J, choose admissible b large by the squarefree-quadratic argument in FOUR-AXIS.md; this also permits prescribed separated growing-mass prime sets in both blocks. The raw A designated radius / Q^2 has limsup <=2(M+1)/sqrt(H); other scalar radius ratios tend to zero as b grows. Each selected B pin ratio is |w|/H <=(sqrt(2)M+1/2)/sqrt(H), and parabolic filler ratios vanish by the earlier inclusion-exclusion count with the new fixed L. First let H grow and then take b sufficiently large: J grows without bound and the physical radius / Q^2 tends to zero. There is no macroscopic collinear B fraction as r grows: any line meets the filler parabola at most twice, and the remaining 2J+2 points are at most a 2/2^r fraction of B (up to the fixed quota offset).

This is only a local collision improvement. The filler support H has unit product E; taking E>=H^3 invokes the previous strict five-axis obstruction, plus per-axis injectivity, giving K_palette>=n/4. The construction in this separation regime cannot solve the little-o root. Increasing the number of simultaneous nonassociate witnesses is not equivalent to global compression.

## Experiments and review

Six complete balanced constructed/control pairs at c=16,20,48,100,200,400. Independent same-worker Python and BigInt implementations agree; exact complete palettes are n^2/2-(J+1) and n^2/2, respectively, with exactly identical measured maximum squared radii. The controls move the designated first-axis scalars inward by 2Q(M+1) and preserve their reflected partners. No global optimization is claimed; finite witness counts are capped (4,4,8,12,12,20 distributed centers) for memory, and the eligible number can be smaller. All 4,089,856 complete mixed distances in the constructed/control pairs are checked, including scalar-axis injectivity and support. The six configurations have 65 transported reflection-orbit identifications (including six special four-axis pins) across 124 actual pins, with max actual pinned fiber four. No asymptotic global improvement, external review, official checker or publication.
