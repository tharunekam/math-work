# A Fibonacci upper recurrence for every original signed sphere sequence

Write h_d for the projective sphere sizes and g_d=layerSize(n,d) for the original four signed generators. At every n>2,

    h_(d+1) ≤ h_d + h_(d−1)       (d≥3),
    g_(d+1) ≤ g_d + g_(d−1)       (d≥4).

The signed inequality also holds for n=2, whose exact sequence is 1,2,2,1,0,... . The starting indices are best possible uniformly: the infinite-group initial values, attained at sufficiently large finite levels, have h₃=10>6+3 and g₄=32>20+11. The inequalities give an explicit nonnegative recurrence defect at every later radius, including the middle and far tail. They do not by themselves assert that the differences g_(d+1)−g_d change sign once.

## Shortlex in the projective quotient

Use the least word for the length-then-lexicographic order on {s,t,t⁻¹}, with s first. Every prefix is canonical. For either translation direction x, a canonical word cannot contain s s, x x⁻¹, or x s x. For the last restriction, the modular relation gives x s x=s x⁻¹ s and the latter spelling is lexicographically smaller. These identities descend to every level.

At d≥2 a node ending in a translation has at most one translation child (continue in that same direction) and at most one rotation child. A node ending in s has a preceding translation x, hence at most one translation child (the direction x⁻¹), and no rotation child. Put A_d=#canonical words of length d ending in a translation, B_d=#ending in s; h_d=A_d+B_d. Thus A_(d+1)≤h_d and B_(d+1)≤A_d. In particular the exact deficit

    b_d = h_d+h_(d−1)−h_(d+1)
        = (h_d−A_(d+1)) + (A_d−B_(d+1)) + (h_(d−1)−A_d)

is a sum of three nonnegative integers for d≥3. Missing translation continuations and missing rotation continuations at depth d are counted in the first and second terms separately.

## Absorbing the exceptional sign lifts

Use the established two-cutoff theorem in the W03 note deep-theory/layers.md. Let m=⌊n/2⌋. For 0≤k≤m the delay D_k=|−T^k|_G−|t^k|_Q equals 2 through A, then 1 through B, then 0. Positive delay means every shortest spelling is pure translation and |t^k|=k; delay zero means some shortest spelling contains a rotation. The latter spelling can always be chosen to start with s: cyclically move its initial run of translations to the end, which keeps its value because its value is t^k. The quotient sign-reflection automorphism exchanges t and t⁻¹ and fixes s.

Except when n is even and B=m, the signed polynomial is

    P_n = 2H_n −(1+X)² + 2X^(A+2)+2X^(B+1).

Fix d≥4, so the initial quadratic correction does not appear at d−1,d,d+1. An added coefficient at d+1 can occur only at d=B or d=A+1.

* At d=B, if B<m the pure words t^B,t^(−B) are two canonical parents. Their directed pure continuations are noncanonical: at k=B+1 positive delay has ended, and either a shorter spelling exists or an equally short spelling beginning in s wins in shortlex. Thus at least two translation slots are missing. If B=m with n odd, the two parents are still distinct and their continuations already have distance ≤m by wraparound. In both cases b_d≥2, enough even if both corrections land at d+1.
* At d=A+1 with d<B, the delay is one. Put k=d. The formula |−T^k|_G=1+|s t^k|_Q gives |s t^k|_Q=k. The same is true for the negative exponent by reflection, and inversion gives |t^(±k)s|_Q=k. Neither canonical pure parent at k has a rotation child. There are two distinct parents since k<B≤m, so b_d≥2.
* If d=A+1>B, then A=B and d=B+1. The added coefficient at d+1 is canceled in the recurrence by the added coefficient at d. There is no remaining cost to absorb. The case d=A+1=B was already covered by the first bullet.

The second exceptional formula, for even n and B=m, is P_n=2H_n+(X^m−1)(1+X)². At d=m−1 the two pure parents t^(±(m−1)) have directed continuations representing the same antipode, so at least one translation slot is missing. At d=m the sole canonical pure antipode parent cannot continue in its own translation direction because that would wrap to distance ≤m−1. Again at least one translation slot is missing. At each of these two radii the possible increase in the correction c_(d+1)−c_d−c_(d−1) is at most one (for the d≥4 under consideration). All other late radii have nonpositive correction. This proves the signed recurrence in every case, using actual absorbed shortlex deficits at the exceptional degrees.

## Uniform consequences

For either sequence u in its valid index range, the normalized weighted size

    φ^(−d) (u_d + φ⁻¹ u_(d−1))

is nonincreasing in d. The drop from index d to d+1 is exactly φ^(−d−1)(u_d+u_(d−1)−u_(d+1)). More generally u_(d+k)≤F_(k+1)u_d+F_k u_(d−1) for k≥0, with F₀=0,F₁=1. At every registered signed modulus this supplies a local upper bound on every possible future rebound in terms of two consecutive observed spheres. The universal weak-unimodality comparison still needs an additional inequality on the defects.
