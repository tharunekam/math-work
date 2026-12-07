# Three possible Eisenstein cube classes for the smallest strip

Let x<y<z be positive integer numerators over their reduced common denominator q. Their cube differences are 721q³, 35929q³ and 35208q³, in the order y−x, z−x, z−y. Here 721=7·103, 35929=19·31·61 and 35208=6³·163. The first two differences have squarefree coefficients, so gcd(x,y)=gcd(x,z)=1. Indeed a common prime cannot divide q by joint primitivity and would have to divide the corresponding coefficient to order at least three. Likewise g=gcd(y,z) divides 6 and is coprime to q. The primitive pair y/g,z/g has cube difference 163·((6/g)q)³.

Write ω²+ω+1=0. For any primitive integers u,v with v³−u³=nQ³ for one of the three positive squarefree n above, factor the difference into v−u, v−ωu and v−ω²u in the Euclidean ring Z[ω]. The only possible common prime ideals divide 3, by primitivity. An Eisenstein prime outside λ=1−ω above any split p|n can occur in v−ωu to exponent 1 mod 3 exactly when the conjugate and v−u are units there. At most one of the two primes over such p divides v−ωu, since their simultaneous occurrence would give p|v,u. Every other prime ideal different from λ has exponent divisible by 3. If 3∤Q there is no λ since 3∤n. If 3|Q, v=u mod 3, u is a unit there, and v−ωu=(v−u)+(1−ω)u has exact λ valuation 1. The units modulo cubes have representatives 1,ω,ω². Unique factorization now gives v−ωu=δγ³ for an Eisenstein integer γ. For each p|n choose either no factor or exactly one member of a conjugate prime pair of norm p. Multiply these choices, the unit, and the prescribed λ exponent; the resulting finite list contains every δ.

Apply this separately to (x,y),(x,z) and (y/g,z/g). The first two have the same λ exponent ε, fixed by 3|q. They give 2·(3·3²)·(3·3³)=4374 candidate pairs. There are four choices for g, and nine units/163-factor choices for the third δ. Its λ exponent is fixed by 3|(6/g)q. On each prime power m=pᵏ, enumerate Eisenstein cubes of residue pairs modulo m. For δ=(c,d) and γ³=(u,v) in the basis 1,ω, the candidate first/second coordinates are −du−(c−d)v and cu−dv since δγ³=second−ω·first. Retain primitive local pairs. For the third class, multiply its two coordinates by g to compare with the original y,z. The common x,y,z,q must obey both integer cube equations mod m, with (x,q) not both divisible by p and the specified λ option at 3. These are necessary conditions; a class is discarded only when no residue tuple survives at a tested modulus.

The full pair-stage run reduces 4374 possible pairs to seven. The full triple-stage run ends with exactly three possibilities, displayed below with δ₃ referring to the normalized pair (y/g,z/g).

| ε | δ₁ | δ₂ | g | δ₃ | point realizing the class |
|---:|---|---|---:|---|---|
|0|9−2ω|33−2ω|3|11−3ω|(2,9,33,1)|
|0|16−15ω|34−15ω|2|17−8ω|(15,16,34,1)|
|1|1−ω|1−ω|1|1−ω|(1,1,1,0) at infinity|

The last representative is the rational projective point at infinity, where all three forms equal λ. Its appearance leaves open the possibility of positive finite points in the same class. The two finite representatives verify the signs and choices by direct substitution with γ=1.

Taking norms of δγ³ gives (v−u)=n·Q³/(Norm(δ)·Norm(γ)³). Therefore the three integral numerator differences y−x,z−x,z−y have fixed rational cube classes. On the first two covers these classes have representatives (7,31,24) and (1,19,18). In the infinity case the representatives are (721/3,35929/3,35208/3), since Norm(λ)=3 and g=1. Passing from the integral numerator differences to the rational root differences multiplies each class by the common factor 1/q. Their product acquires the cube 1/q³, so the rational Vandermonde M=(y−x)(z−x)(z−y)/q³ has class M₀=5208,342, or 721·35929·35208/27, respectively. Unknown points on each surviving cover remain possible.

To reproduce the full exact counts use Node.js, in this directory:

    node pair_cover.js > pair_cover.json
    node triple_cover.js > triple_cover.json

The short independent replay uses only 81,16,49,13,19,31. Additional powers in the full program are redundant for the final three-class result.
