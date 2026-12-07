# Exact rational cross-correlation dichotomy for quartic Singer gap spectra

Fix K=F_Q of characteristic p and E=F_(Q⁴). Let θ,η be any two degree-four elements over K. Write C_θ,C_η for the (Q+1)-site modular B₃ rows in G=E^*/K^* consisting of the projective lines spanned by 1,θ and 1,η respectively, in multiplicative notation. Write Δ_θ for the Q(Q+1) proper directed quotients of two different C_θ sites. Each is uniquely represented by the modular B₂ property. The comparison concerns the full exact cyclic differences after taking discrete logarithms.

For coprime integers r,s≥1 consider the pairs z∈Δ_θ,w∈Δ_η with z^s=w^r. Write r₀=r/p^v_p(r), s₀=s/p^v_p(s). If r₀≠s₀ there are **at most 8r₀s₀(Q+1)** such pairs. The individual gap spectra have size Q(Q+1), so this is a power saving at fixed multipliers. If r₀=s₀, then both are one. In this case all Q(Q+1) matches occur, one per first gap, or there are no matches at all. The precise test is

    τ_θ^(1/r) = τ_η^(1/s),

where the unique roots are taken by inverse characteristic Frobenius and τ_θ is the cross ratio of the four ordered conjugates θ,θ^Q,θ^(Q²),θ^(Q³), with the convention below. In particular comparison of any two quartic Singer spectra at equal scale has exact full-or-empty overlap. These results apply as upper bounds on exact integer gap matches between any two residue-injective physical lifts of these line subsets, since an exact integer match reduces to a modular one and directed differences have distinct nonzero residues.

## The cross-ratio surface

After scalar extension to an algebraic closure, the four conjugate coordinates on E give an invertible linear coordinate change on the ambient projective space P³. A projective element z has coordinates z_i=(z,z^Q,z^(Q²),z^(Q³)) before this change is inverted, with a common scalar immaterial. Define

    P_τ(x)=(x₁−x₃)(x₂−x₄)−τ(x₁−x₄)(x₂−x₃),

and choose τ_θ such that P_(τ_θ) vanishes on the four conjugates of θ. They are distinct, so τ_θ is neither zero nor one. Every proper quotient from the line is a Möbius transform of θ with coefficients in K. Its four conjugates are distinct and their cross ratio is τ_θ. Conversely if an E-element has four distinct conjugates and their cross ratio equals τ_θ, a unique Möbius map sends the first three conjugates of θ to the first three conjugates of z; equality of cross ratios gives the fourth. Conjugation by Q then fixes the projective coefficient tuple of the map, by uniqueness. Normalizing one nonzero coefficient to 1 exhibits all its coefficients in K. Its numerator and denominator are two distinct points of the line, realizing the projective class of z as a proper quotient. Scaling a representative by an element of K^* preserves this test.

## Irreducibility after a power substitution

For k prime to p the homogeneous polynomial P_τ(x₁^k,x₂^k,x₃^k,x₄^k) defines an irreducible degree-2k surface over the algebraic closure. To see this, set x₄=1, Y=x₂, Z=x₃. Its equation is

    B(Y,Z) x₁^k = A(Y,Z),
    B=(1−τ)Y^k+τZ^k−1,
    A=Y^k Z^k+(τ−1)Z^k−τY^k.

In the Laurent polynomial ring in Y,Z the nonconstant B is squarefree since its derivative in Y is a unit. No irreducible component of B divides A: at B=0 substitution of Z^k=(1−(1−τ)Y^k)/τ gives A=(τ−1)(Y^k−1)²/τ. The possible common zeros are finite, which excludes a shared curve component. Choose any irreducible divisor of B. The local valuation of B/A at this divisor is exactly 1. The polynomial T^k−B/A is Eisenstein there and hence irreducible over the rational function field in Y,Z. Replacing T by 1/x₁ and using coprimality of A and B gives irreducibility of the Laurent equation. The homogeneous form has no coordinate factor, as follows directly by setting each coordinate to zero. It therefore stays irreducible after homogenization. This also covers k=1. For k=p^a k₀, the reduced equation is P_(τ^(1/p^a))(x₁^k₀,…,x₄^k₀), since the original polynomial is its p^a-th power.

## Intersection and rational-point count

Bézout's integer identity for r,s produces a unique t∈G with z=t^r and w=t^s whenever z^s=w^r. In additive coordinates if ru+sv=1 then t=uz+vw; substituting verifies both equations and uniqueness without requiring either multiplier to be a unit modulo |G|. Thus every match gives a different K-rational projective point in the intersection of the reduced pullbacks for r and s. When r₀≠s₀ their degrees differ, so the irreducible surfaces have no common component. Their intersection has total curve degree at most h=4r₀s₀ by projective Bézout.

Here is an elementary point bound that works even if a curve component is not defined over K. At most h(Q+1) K-planes contain any whole component, since each component contains two distinct geometric points and at most Q+1 rational planes contain their line. Each other plane meets the intersection in at most h points, by the degree bound. Count incidences of rational points with all rational planes. Each point lies on Q²+Q+1 planes, each exceptional plane contains at most Q²+Q+1 rational points, and there are Q³+Q²+Q+1 planes in total. The resulting upper bound is at most h(2Q+2), as asserted. The four conjugate coordinates are taken by a projective linear change from a K-basis, so planarity and degree here are computed in the ordinary underlying P³ over K.

If r₀=s₀=1, both power maps are automorphisms of G. The conjugates of the common parameter t for a proper quotient remain distinct under a Frobenius inverse. Its cross ratio must be both τ_θ^(1/r) and τ_η^(1/s). If these differ there is no match. If they agree, every z∈Δ_θ gives t then w=t^s with four distinct conjugates of the required η-cross-ratio, and the descent argument realizes w∈Δ_η. This proves the exact dichotomy.

The bounded-exception result is about modular scaled equalities of two directed pairs, a four-site correlation. It does not give a proof for arbitrary infinite B₃ sets.
