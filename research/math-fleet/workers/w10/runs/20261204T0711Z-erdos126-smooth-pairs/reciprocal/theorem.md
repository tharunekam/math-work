# Extracting a positive prime-sum clique from a matched smooth rectangle

Let S be a finite set of rational primes. A rational S-unit is a nonzero rational number all of whose numerator and denominator primes lie in S. Suppose U,V are finite sets of rationals such that every u+v is a positive S-unit. Suppose distinct u₁,…,uₙ in U and distinct v₁,…,vₙ in V, with n≥2, lie on a single curve

    (uᵢ+β)(vᵢ−β)=−t²,

where β,t are rational and t≠0. Then one can explicitly construct n distinct positive integers such that their pair sums, and also the integers themselves, are supported on S∪{2}.

Set rᵢ=uᵢ+β, so vᵢ=β−t²/rᵢ. Diagonal positivity ensures rᵢ²≠t². Define xᵢ=(rᵢ+t)/(rᵢ−t). A direct identity gives

    (xᵢ+xⱼ)²/(xᵢxⱼ) = 4 (uᵢ+vⱼ)(uⱼ+vᵢ) / [(uᵢ+vᵢ)(uⱼ+vⱼ)].

The right side is strictly positive, so all xᵢ have the same sign. Fix p outside S∪{2}. The right side is a p-unit. If vₚ(xᵢ) and vₚ(xⱼ) differed, vₚ(xᵢ+xⱼ) would equal their minimum, contradicting 2vₚ(xᵢ+xⱼ)=vₚ(xᵢ)+vₚ(xⱼ). Hence all xᵢ and all xᵢ+xⱼ have the same p-valuation. Dividing by x₁ makes all vertices positive rational S∪{2}-units whose pair sums are also units in this group. Multiplying by the common denominator introduces only primes in S∪{2}. Distinctness follows since the displayed Möbius map is injective. No anchor values β or β−t are required in V.

## A test that uses only U and V

Map each grid point (u,v) to (X,Y)=(u−v,uv). Translation matches become vertical lines. The new matches lie on nonvertical lines Y=βX+γ with β²−γ a nonzero rational square. Every point on such a line belongs to the required hyperbola. No two points on it can repeat either coordinate. For two different grid points write D=(u−v)−(u′−v′). When D≠0, the slope is (uv−u′v′)/D and

    D²(β²−γ)=(u−u′)(v−v′)(u+v′)(u′+v).

Thus the criterion can be applied directly to an already constructed rectangle by enumerating secant lines, with exact rational square tests. It does not require integers with smooth internal pair sums as input.

For the asymptotic problem, a sufficient target is such a family of independently obtained rectangles with S-size k and a reciprocal matching of size n satisfying k log n/n→0, with n large enough on every dyadic scale for interpolation. For example, for each positive gain g and all sufficiently large integers j, a matching of at least 2ʲ vertices for which (k+1)g j≤2ʲ suffices by taking subsets and the registered dyadic reduction. The old translate-overlap test asks instead for many u,v with u−v fixed. A large rectangle by itself proves neither condition. The published Erdős–Stewart–Tijdeman rectangle construction gives a very long and a much shorter side, through repeated additive shapes in a smooth set. Its theorems do not control a negative-square reciprocal matching, and the smaller side is a hard ceiling on the gain. <https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/cm_1988_66_1_37_0_0.pdf>

## Necessity for one proposed type of conversion

For n≥6 suppose uᵢ are distinct, vᵢ are distinct, xᵢ are distinct rationals, and nonzero rational αᵢ,ρᵢ satisfy xᵢ+xⱼ=αᵢρⱼ(uᵢ+vⱼ) for all i≠j. Then the matching is either a fixed translate or lies on a negative-square hyperbola as above.

Put hᵢ=αᵢ/ρᵢ. Symmetry gives hᵢuᵢ−hⱼuⱼ=hⱼvᵢ−hᵢvⱼ. If the hᵢ are all equal this states that uᵢ−vᵢ is constant. Otherwise adding the equations around every triangle shows the points (hᵢ,vᵢ) are collinear. Their line is nonvertical, hence vᵢ=A hᵢ+β. Here A≠0 by distinctness. It follows that hᵢ(uᵢ+β)=B, with B≠0. Thus putting wᵢ=uᵢ+β gives (uᵢ+β)(vᵢ−β)=AB=L≠0.

Consider the symmetric matrix Hᵢⱼ=B zᵢzⱼ(wᵢwⱼ+L), where zᵢ=ρᵢ/wᵢ. For i≠j it equals the specified xᵢ+xⱼ. Both H and the fully filled matrix (xᵢ+xⱼ) have rank at most two. Their difference is diagonal and has rank at most four, leaving at least two diagonal entries equal as n≥6. On such two indices i,j the same two-by-two principal determinant is both −(xᵢ−xⱼ)² and B²zᵢ²zⱼ² L(wᵢ−wⱼ)². Hence −L is a nonzero rational square. This classifies the matching shapes allowable under one cross entry per output edge with independent rational row and column scalings. General conversions need not have this form.

## Exact numerical scopes

The positive witness at smoothness cutoff 19 uses nine rational parameters y∈(0,1); all the integers have prime support among 2,3,5,7,11,13,17,19. Taking the common index T in the JSON, Uᵢ=T/yᵢ−T and Vᵢ=T−T yᵢ gives (β,t)=(T,T), all 81 cross sums smooth, and maximum overlap under any translation equal to one. The resulting primitive positive integers are 60, 84, 105, 140, 168, 210, 252, 280 and 336. All 36 distinct pair sums were checked. The search intentionally selected yᵢ by pair compatibility, so this nine-point example illustrates the stronger matching condition without proving that asymptotic construction is easier. Indeed on y∈(0,1) with y and 1±y rational units, asking for 1−yᵢyⱼ to be a unit amounts to a unit-pair-sum condition under x=(1+y)/(1−y). No asymptotic gain follows from renaming variables this way.

The second experiment built 24 rectangles without using an input clique. For each of four fixed prime cutoffs and six fixed sets V of six nonnegative integers it found every positive u≤12000 for which all u+v were smooth. An exact secant-line census then found largest reciprocal matching sizes 3, 4, 4 and 4 across the six patterns at cutoffs 13, 19, 29 and 37. These are small witnesses for the mechanism on independently generated inputs. They do not supply the required asymptotic matching or solve the registered root.
