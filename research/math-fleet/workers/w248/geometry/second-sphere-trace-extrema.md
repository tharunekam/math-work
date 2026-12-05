# The second sphere at every even trace-extremal modulus

Let B=[[10,3],[3,1]], n=tr(Bʲ), j≥2, and use the registered modular generators. In the projective graph the radius-(8j+1) sphere loses at least 20 vertices relative to the integral sphere. In the full signed graph it loses at least 40. These universal lower bounds are sharp, since both are attained at j=2 (n=119). The radius-8j losses were already exactly 4 and 8 respectively by the first-collision theorem.

## Explicit witnesses

The four positive cyclic matrices used here are [[10,3],[3,1]], [[7,9],[3,4]], [[4,9],[3,7]], [[1,3],[3,10]]. Call them Cᵢ. They are determinant-one, trace-11 cyclic forms of the same length-eight projective word T³ S T⁻³ S. In particular Cᵢ^{±1} admit the required signed representatives at cost eight. For each of the 24 rows in the attached certificate choose a side and a short, fixed determinant-one matrix A. Its two candidate endpoints are

    A Cᵢʲ, A Cᵢ⁻ʲ        or        Cᵢʲ A, Cᵢ⁻ʲ A.

Since Cᵢʲ+Cᵢ⁻ʲ=nI, these endpoints project to the same class modulo n. At j=2, the exact exhaustive integral BFS provides a word of length 17 containing a rotation for every one of the 48 endpoints. The certificate contains both the matrices and all 48 spellings. At any larger j extend that spelling on the Cᵢ side by j−2 copies of the appropriate length-eight word. This puts all 48 projective endpoints in the integral ball of radius 8j+1. Each spelling contains a rotation and therefore provides both integral signed lifts at the same cost.

To see that all 48 *integral* candidates remain distinct projectively, let U₀=0, U₁=1 and U_{j+1}=11Uⱼ−U_{j−1}. Every endpoint has the form UⱼP−U_{j−1}Q where P is the recorded side product with Cᵢ or Cᵢ⁻¹ and Q=A. Each entry of Q has absolute value at most one. For j≥2, 0<U_{j−1}/Uⱼ≤1/10 by induction. A signed equality between two endpoints would imply every entry of P∓P′ has absolute value ≤1/5. Integrality forces P=±P′ and then Q=±Q′ with the same sign. This would already give a collision between integral endpoints at j=2, contrary to the certificate.

Thus there are 24 disjoint pairs in the projective integral ball whose images coincide modulo n. Their 96 signed lifts give 48 disjoint pairs in the signed integral ball, because modulo n the endpoint matrices in a pair are negatives of one another. Further coincidences across pairs could only increase the ball deficit. Subtract the exact prior ball losses 4 and 8. The claimed sphere deficits are 24−4=20 and 48−8=40 respectively.

## Verification data

The signed and projective factors here refer to the registered full group and its central sign quotient. The integer certificate and exact witness generator are e65ecf0f89edfb9ca03d74f7a614da630340685d and fc9a9f760d80d829a149308174ed502c03ad174b. Independent integer-shell enumeration at 1a24bf30cd276ad03c6d8362038f6cacd71a055c gives projective sphere deficits 4,20,258,1067 at radii 16 through 19 for n=119, 4,20,369 at radii 24 through 26 for n=1298, and 4,20 at radii 32 and 33 for n=14159. These computations give sharpness; the argument uses the single finite 48-word certificate for every j.
