# A second exact first-sphere family has a growing collision deficit

Let C_k=[[k,1],[1,0]], λ=(3+√13)/2 and α=λ^(1/4). For every j≥2 put L=8j−1, U=C₂ C₃^(2j−1), n=tr U. The levels begin 86, 938, 10232, 111614. In the exact registered signed SL₂(ℤ/n) metric the integral ball first loses points at radius L, and

    g_n(L)=g_∞(L)−2L.

The corresponding projective sphere loses exactly L points. In each case all nonsingleton fibers at the first loss have size two. Thus the bounded deficit eight in the companion equality family is special: here the very first signed sphere deficit is unbounded and grows asymptotically as (2/log α) log n. At n=86, radius 15 has 6,358 rather than 6,388 signed points. At n=938 the analogous deficit at radius 23 is 46.

## Which cyclic words can be shortest?

The companion paper exact-extremal-systoles-and-first-spheres.md gives the general spectral lower bound J(n), the parabolic exclusion, and the translation-run norm bound. For the indicated n,L the following inequalities hold for every j≥2:

    ρ(U) > 0.9735 α^L,        n≥86.

In the orthonormal eigenbasis b,b' of C₃, with b proportional to (λ,1), we have tr U=λ^(2j−1) bᵀC₂b−λ^(−2j+1)(b'ᵀC₂b'). The second quadratic form is 2−bᵀC₂b<0. The first term divided by α^L exceeds 0.9741 by the rational calculation in the checker. Finally ρ(U)>n−2/n≥(1−2/86²)n; the trace n is increasing from j=2, by the positive entries of C₃²≥I entrywise. Thus J(n)=2 log ρ(U)/log α>2L−1. Cayley–Hamilton gives U²≡−I mod n, and the two signs are available in the signed group at the same cost. The shortest kernel length is exactly 2L in both groups.

Take any geodesic spelling of a projective kernel word at that shortest length. It is cyclically reduced as a spelling: a shorter cyclic conjugate would still lie in the principal kernel. The hyperbolic trace is nonzero and, up to sign, must equal either n²−2 or n²+2. Indeed |tr W|≤α^(2L)+α^(−2L)<2n²−2 and tr W≡±2 mod n² for the signed representative chosen to reduce to ±I. Here it is the **trace** congruence derived from the determinant identity that uses the square modulus. The parabolic branch costs at least n>2L (n=86 initially and it grows by a factor greater than 2 at each j).

Write f(k)=exp(asinh(k/2))/α^(k+1). The product of the f(k) over translation runs must be at least ρ(U)²/α^(2L)>0.947. The checker gives

    f(1)<0.947,  f(5)<0.947,  f(2)^4<0.947,
    f(4)^2<0.947,  f(2)f(4)<0.947.

The function f(k) is decreasing for real k≥3 by differentiation; all factors are at most one. Thus the only possible anomalous runs are at most three 2s, or one 4 with no 2. All other runs are 3. Modulo four their total cost 2L is 2, so exactly two runs are 2, and there are 4j runs in total. Neighboring translation signs must alternate: for same signs and run lengths k,l∈{2,3}, the Frobenius norm of the two adjacent factors has square (kl−1)²+k²+l²+1. Its ratio to the product of the two operator norms is below 0.9 for each of the four cases. Combining this strict loss with the other unit bounds would contradict the required 0.947, including a join across the cyclic cut.

## The two shorter runs must be opposite

In the cyclic trace we may therefore pair alternating runs using T^k S T^(−l) S⁻¹=C_k C_l. Let r=2j−1. Up to exchanging the two gaps, the trace is

    t_d=tr(C₂ C₃^(r+d) C₂ C₃^(r−d)),     0≤d≤r.

With E=diag(1,0) we have C₂=C₃−E. The constant and both linear terms of the trace expansion are independent of d. The quadratic term is (C₃^(r+d))₁₁(C₃^(r−d))₁₁. Put V₀=0,V₁=1,V_(k+2)=3V_(k+1)+V_k. Then (C₃^m)₁₁=V_(m+1), and the two-root formula V_k=(λ^k−(−λ⁻¹)^k)/(λ+λ⁻¹) gives

    t_d−t_0=(−1)^(d+1) V_d².

The central value t₀=tr(U²)=n²−2. A possible shortest trace differs from it by either zero or four. For d>0 the displayed difference is either negative, one, or at least 100 when positive, since V₁=1,V₂=3,V₃=10. Hence d=0. This describes every shortest kernel spelling: the two identical halves are a period with one 2-run and all remaining 3-runs.

## Counting actual endpoint pairs

There are two cyclic orientations distinguished by the sign of the unique 2-run in one period. Each gives exactly L different linear period spellings by changing its starting letter: any proper period would repeat the unique short run. The two orientations are disjoint. They yield 2L **distinct integral projective matrices**. For completeness, if the cut is inside a translation run or immediately after the preceding rotation, use its sign e. At a cut immediately before a rotation take the preceding translation sign e. For e=+, the matrix has a unique spelling in the free positive shears R=T and H=S T⁻¹ S⁻¹. The possibly split initial/final positive translation run contributes R at the two ends and each complete negative run contributes a power of H bracketed by the two rotations in the marked spelling. One of the end pieces may be empty. Thus the positive word recovers the cut marked spelling by expanding each H-block as s t^(−k) s. The freeness of the positive shear monoid follows, for example, by peeling off the larger of the two rows of its determinant-one matrix. For e=− conjugation by diag(1,−1) gives the same decoding; the two types are distinct because the off-diagonal entries have opposite signs and the diagonal entries are positive. No inverse pair is a singleton since these matrices are hyperbolic.

For any pair at first loss, concatenate the two half spellings as x y⁻¹. The classification forces y=x⁻¹ and x is one of the 2L matrices above. Conversely each has trace n after the sign convention and its square reduces to −I, so it collides projectively with its inverse. This gives L two-point fibers. Every marked half contains rotations, so both signs occur at the same cost and the signed deficit is 2L. All prior balls inject by the shortest-kernel bound. The numerical BFS independently verifies every projective and signed rank through the first change for j=2 and j=3.
