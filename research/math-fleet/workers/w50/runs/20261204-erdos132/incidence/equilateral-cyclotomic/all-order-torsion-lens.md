# Classifying the cyclotomic lens when all realized directions are torsion

Assume a finite physical set in an abelian cyclotomic field, normalized at a diameter 0,1. Suppose all embeddings preserve the distance classes and their maximality, the diameter graph is a matching, and every nonzero difference w has w/conj(w) a root of unity. In particular all distances of other sites to 0 and 1 are strictly less than one in every conjugate. The hypotheses are supplied, for example, by the W50 one-rare prime-power descent when every difference is a p-unit in Q(ζ_(2p^a)), since conjugation fixes the only prime above p and Kronecker applies to w/conj(w).

## A strict torsion chord comparison

For roots τ≠1 and λ, suppose |1−στ|<|1−σλ| at every embedding. Put k=ord λ. Then either k=2 or k∈{3,4,5} with τ,λ∈μ₆₀. This elementary comparison has no ambient-order assumption.

Indeed first send λ to exp(2πi/k). Every conditional conjugate of τ lies in the OPEN arc |arg|/(2π)<1/k. Suppose k≥6. Increasing the exponent at any prime already in k gives a full p-point equally spaced grid after fixing the remaining primary components and all k-th roots. This cannot fit the open arc of length ≤1/3. A new odd prime power q=p^e produces, after fixing other components, a translated and rotated primitive-q grid. Its largest circular gap is at most 2/q (at most one of any two neighboring residues is divisible by p), so its points cannot fit an open arc of length ≤1/3. A new power of 2 with exponent at least two produces a primitive grid of largest gap ≤1/2. Thus τ∈μ_lcm(2,k). For even k there is no eligible nonidentity root; for odd k after the chosen embedding its only possibilities are the two first primitive 2k-th steps. Hence globally τ²=λ or τ²=λ⁻¹, and |1+στ|>1 at every embedding. The primitive 2k-th root of exponent k−2 is within 2π/k of −1 (k odd, gcd(k−2,2k)=1). Its distance from −1 is 2sin(π/k)≤1 when k≥6, contradiction.

At k=3 the open arc has length 2/3. It excludes every extra 3-power, every new odd prime p^e≥7, and every 2^e≥8 (largest gap ≤1/4). Thus only μ₆₀ remains. At k=4 its length 1/2 excludes every extra existing 2-power and every new p^e≥5; μ₁₂ remains. At k=5 its length 2/5 excludes any extra 5-power, new 2^e≥4, and new p^e≥5; μ₃₀ remains. In these statements a grid with a complementary gap equal to the excluded closed arc is already impossible by strictness. The conditional grids follow directly from the Chinese remainder theorem on Galois exponents, with the kernel at an increased primary exponent containing its entire top prime step.

## Six exceptional nonreal sites

For nonreal z put a=z/conj(z), b=(1−z)/(1−conj(z)), c=b/a. None of a,b,c is 1: if c=1 subtraction gives a=b=1. Then
\[
 z=(1-b)/(1-c),\qquad 1-z=b(1-a)/(a(1-c)).
\]
The factors a,b,c are roots of unity, and hence both numerator chord lengths are strictly smaller than the denominator chord length in every embedding. If c=−1, the point z=(1+a)/2 lies on the unit-diameter circle. Otherwise the one-inequality lemma puts all three roots in μ₆₀. Compare their least absolute angular residues at every primitive exponent modulo 60; the adjacent code is entirely integer arithmetic. Only (a,b)=(ζ₆₀^e,ζ₆₀^(−e)) occur, with e=±6,±10,±18. Thus there are exactly six candidates outside the real diameter line and the diameter circle. They lie on the perpendicular bisector at z=1/(1+b), with b a primitive sixth or tenth root. The center 1/2 is on the real diameter line, as are any other real sites.

If there are two diameter directions neither parallel nor perpendicular, their common midpoint is already known. In each normalized frame any noncircle noncentral site must lie on its diameter axis or its perpendicular. Intersecting the two crossed pairs of axes shows that only the center can be off the diameter circle. For two perpendicular diameters, their union of permissible noncircle sites is finite, at most the center and the six heights on each axis.

If x is a real site strictly between 0 and 1 and z=(1+a)/2 is a nonreal diameter-circle site, put λ=(z−x)/(conj(z)−x) and τ=a²/λ. Then |1−στ|=|2σx−1||1−σλ|, as follows from (2x−1)(1−λ)=a−λ/a. If τ=1 then x=1/2. If λ=−1 then x=Re(z). Otherwise the comparison gives a∈μ₁₂₀. Hence the presence of any grid point whose phase is outside μ₁₂₀ limits all real sites besides the center and diameter endpoints to one possible point, its vertical projection.

## Odd prime-power specialization

Suppose additionally the phases are in μ_(2p^a) and all differences are p-units. A nonreal point on the diameter circle would be z=(1+a)/2 with a≠±1. Its prime-to-2 p-primary component has nontrivial reduction at every prime over 2, so v₂(1+a)=0 but v₂(z)<0. This contradicts being a p-unit. Thus for p≥7 all sites are collinear. For p=3 only the two nonreal exceptional sites c±=1/2±i/(2sqrt 3) remain. Fix either one. For any real outsider 0<x<1, the root τ=(x−c)/(x−conj c) satisfies, under all σ,
\[
 |1−στ|=\frac{2h}{\sqrt{(\sigma x-1/2)^2+h^2}}>1,\qquad h=1/(2\sqrt3).
\]
Consequently ord τ<6, by taking its first primitive conjugate. Order 2 gives x=1/2 (not a 3-unit). Order 3 gives |x−1/2|=1/6: x=1/3 or 2/3, but one of x,1−x then has nonintegral reciprocal 3/2. No other real point can exist. The complete noncollinear configuration has at most four sites. This closes the putative isolated-triples exception once the independent prime-support descent is granted.

For p=5 the four nonreal possibilities are z_s=1/(1−ζ₅^s), s=1,2,3,4. The two opposite indices s,−s cannot coexist since a conjugate of their difference has absolute value cot(π/5)>1. At most two nonreal sites remain. If one is present, its imaginary magnitude in all embeddings is ≥tan(π/10)/2. The same calculation for a real outsider x gives |1−στ|>2sin(π/10), hence ord τ<10. Excluding order 2 as above leaves τ=ζ₅^j. Solving shows that x=(1+ζ₅^(s+j))/((1−ζ₅^s)(1−ζ₅^j)); similarly 1−x has numerator equal, up to a root of unity, to 1+ζ₅^(s−j). The p-unit assumption excludes j=±s, as one numerator is 2. Only the two remaining j are possible, so at most two further real sites and at most six actual sites in total. These arguments concern necessary conditions on configurations, and their applications use the separately established prime-support descent.
