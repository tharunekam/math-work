# An equilateral diameter triangle rules out a unique rare distance for finite rotation groups

**Theorem.** Let A consist of at least four distinct points of the real Euclidean plane. Suppose the ratios of equally long directed nonzero displacements generate a finite subgroup of C*. If two diameter edges meet, then A has at least two distinct positive distances with at most |A| unordered realizations each. Equivalently, any one-rare configuration of this type on at least four sites has a matching for its diameter graph. There is no bound on the order of the rotation group or on |A|. This leaves the case of a matching, including a unique diametrical edge, open.

Assume otherwise. The integral-diameter argument in the parent directory reduces the incident edges to an equilateral diameter triangle. Normalize it to 0,1,t, with t=exp(iπ/3), allowing reflection. Its three edges are the only diameters. The group is μ_m (6 divides m), K=Q(ζ_m), and all sites belong to K. For any nonzero displacement v, 1/v lies in Z[ζ_m]. At every complex embedding of K, the sites remain distinct, old length equalities are preserved, the diameter is still the old unique rare class, and the largest length is one. No additional old class may reach diameter one, since its pairs would then be diametrical and hence rare. These conclusions use only an upper bound on planar diametrical pairs together with the principal reciprocal theorem.

## Exact phases at a further site

For any further z, u=(1−z)/z and v=(t−z)/z are units of Z[ζ_m] by applying the lens-unit result in both anchored diameter charts. Thus q₁=u/conj(u) and q₂=v/conj(v) are roots of unity: they are algebraic integers and every conjugate has modulus one. Put

    x=t q₂,    y=conj(t) q₂/q₁,    D=1−x−y.

Elimination using v=t u+(t−1), u=q₁ conj(u) and v=q₂ conj(v) yields

    Dz=t−y,    D(z−1)=x−conj(t),    D(z−t)=t x−conj(t)y.

For example, multiplying the definitions of x and y by the common factor z(conj(t)−conj(z))(1−z) and expanding proves the equations, using t²=t−1 and t+conj(t)=1. If D=0, the first relation forces y=t and x=conj(t), hence q₁=t². This is precisely the pencil circle through 0,1,t (it contains t and its phase is nonreal). Any other point on that circumcircle is more than one unit from the anchor opposite its open 120-degree arc. Thus D≠0 for a further site.

For j=0,1,2 let Eⱼ be |D|² minus the squared modulus of the corresponding numerator. Each Eⱼ is a totally positive algebraic integer since the three corresponding distances are strictly less than one in *every* embedding. Written in harmonics,

    E₀=1−2Re x−2Re(t y)+2Re(x/y),
    E₁=1−2Re(conj(t)x)−2Re y+2Re(x/y),
    E₂=1−2Re x−2Re y+2Re(t x/y).

If all three Eⱼ equal one, the three anchor distances agree, giving the centroid (1+t)/3; it is included below. Otherwise take Eⱼ≠1.

## A term of bounded order

Every totally positive algebraic integer E≠1 has normalized trace greater than 7/5. Indeed, for s>0, s≠1, minimize

    f(s)=s−(7/10) log(s)−(14/15) log|s−1|.

The two minima, on either side of one, are at 3/10 and 7/3, by differentiation. At 3/10 use log(10/3)>7/6 and log(10/7)>1/3. These follow from log((1+h)/(1−h))≥2(h+h³/3) for 0<h<1. At 7/3 use log(7/3)<9/10 and log(4/3)<3/10, consequences of log(s)≤(s−1)/√s for s≥1. Both minima exceed 7/5. Average over the conjugates and use |Norm(E)|, |Norm(E−1)|≥1.

A signed real root pair ±2Re(ξ) has normalized trace ±2μ(k)/φ(k), k=ord(ξ). Each Eⱼ consists of 1 and three such pairs. If all their φ(k) exceeded 14 they would be at least 16, so the excess over one would be at most 6/16<2/5. At least one term therefore has φ(k)≤14. Since φ(k)≥√(k/2) (check each prime power), it suffices to enumerate k≤392; the largest qualifying order is 42.

Each term is an integral power of t times the phase of a ratio of rays from z to two anchors, or its inverse: q₁ describes the pair 0,1, q₂ the pair 0,t, and q₂/q₁ the pair 1,t. A cyclic relabeling of the three anchors followed by the restoring Euclidean similarity makes that pair play the role 0,t. Reversing its order inverts the phase. Thus, in one of the three normalized orientations, x lies in μ_M with M=lcm(6,k). The complete possible M list is 6,12,18,24,30,36,42,48,60,66,78,84.

## A second bounded phase

First suppose that x or conj(t)x has order k'>6. Choose an embedding sending that root to exp(2πi/k'). In that embedding the constant term of E₀ or E₁, as a function of y, is strictly negative. The remaining two terms combine to one sinusoid. Positive E therefore excludes an arc of width greater than π (if its amplitude is zero, all phases are excluded).

Write N=ord(y). For a prime p|M, if p^a exactly divides N and a>v_p(M), the conjugations fixing μ_M and the prime-to-p coordinates give a full grid of p^(a−v_p(M)) equally spaced phases of y. Their average first harmonic is zero, contradicting positivity with negative constant term. For p∤M, p^a exactly dividing N, holding the other primary coordinates fixed gives a rotated grid of primitive p^a-th roots, with maximum gap 4π/p^a. This follows from the Chinese remainder theorem; its allowable exponents are precisely the integers prime to p. As M is divisible by six, p≥5 and the maximum gap is less than π. Hence N divides M.

Otherwise x∈μ₆ (the other candidates of order ≤6 are primitive fourth or fifth roots and conj(t)x has order 12 or 30). For x=1 or conj(t), one of E₀,E₁ is identically zero. For x=t, E₁ has negative constant term. For x=t² or t³, respectively E₀ or E₁ has constant 2 and amplitude 4. For x=t⁴, E₁ has constant 3 and amplitude 2√3. In every possible case an arc of width at least π/3 is forbidden. Thus p^a≤12 for primes outside six, and p^(a−1)≤6 for p=2 or 3. Consequently N divides 27720=8·9·5·7·11. This generous bound makes all remaining enumeration finite.

## Exact finite verification

The first replay enumerates the smaller grids and the six exceptional x at order 27720. It removes repeated fractions and checks E₀,E₁,E₂ at all Galois embeddings, stopping on the first certified failure. It covers 189,144 distinct parameter pairs. In 150,919 cases an interval-certified negative value excludes the pair; in 38,107 cases an exactly vanishing trace of Eⱼ² proves zero. There are no undecided signs. The 118 survivors have conductors 6,12,18,24,30,60.

The sign checker uses integer fixed-point arithmetic with scale 10¹³. Alternating arctangent sums and Machin's identity bracket π in an interval of width below 650 units. The angle is reduced to [0,π/2]; approximation of the argument costs fewer than 165 units. Sixteen steps of the cosine Taylor recurrence with directed integer truncation cost fewer than 34 additional units: the successive term-error multipliers after the first step are at most (π/2)²/12, and the alternating remainder is less than one unit. A 4096-unit tolerance for a sum of three doubled cosines dominates these errors. A borderline value is accepted as zero only if its rational trace-square, evaluated by integral Ramanujan sums, is zero.

The second replay works in exact power bases of Q(ζ_N). It rejects 81 candidates whose reciprocal displacements to an anchor are not algebraic integers. It checks all reciprocal and unit conditions and reconstructs the phases for the remaining 37 sites (1 at conductor 6, 12 at 24, 24 at 60). All are in Q(ζ₁₂₀). The last replay closes them under the three cyclic anchor rotations, which adds no sites. Among the 666 pairs of distinct extra sites, 288 have integral reciprocal displacement, a necessary condition. Integrality can be checked in the smaller cyclotomic field: being an algebraic integer is intrinsic and cannot be gained in a larger field.

Every original configuration must be one of the cliques of this 37-vertex graph together with the anchors. There are exactly 1,902 such sets, including the bare triangle. For each, the replay counts exact squared distances and their unordered multiplicities. At sizes 3,4,5,6,7,8,9,10 there are respectively 1,37,288,672,648,240,14,2 sets. The minimum rare counts are 1,2,4,4,6,6,6,8. No larger clique exists, and no one-rare configuration of size at least four survives. Pair integrality and sign conditions are used only to rule candidates out; this superset census does not presume that all cliques have torsion rotations or diameter one.

This is a conventional proof with executable exact characteristic-zero checks. A complete native Lean certificate of the whole classification is still required for a formal submission. The W50 relative-field worker independently obtained the same 37-site candidate list by a different finite conductor argument.
