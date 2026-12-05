# Exact injectivity at the extremal radius in the original finite modular groups

Let α=((3+√13)/2)^(1/4), β=α⁴, and R(n)=⌊log_α n⌋. Let B=T³ST⁻³S⁻¹=((10,3),(3,1)) in the integral signed modular group. Put L₀=2, L₁=11, Lⱼ₊₁=11Lⱼ−Lⱼ₋₁, so Lⱼ=tr(Bʲ). The same conclusions hold in the signed modular group with S,S⁻¹,T,T⁻¹ and its projective group, using in each case its corresponding finite quotient.

**For every n≥21, reduction is injective on the entire integral ball of radius R(n) unless n=Lⱼ for some j≥2.** At each of these exceptions, R(n)=8j and all smaller balls remain injective. The first affected projective sphere has exactly **four** fewer vertices than its integral counterpart. The first affected signed sphere has exactly **eight** fewer. The principal systole in each metric is exactly 16j at n=Lⱼ. First exceptions are n=119,1298,14159,154451, with exceptional radii 16,24,32,40.

For 2≤n≤20, the shortest nontrivial principal word has length n in both metrics, and the first nonintegral sphere occurs at ⌈n/2⌉. At n=2 the signed scalar −I also belongs to the kernel. At n=19 that first exceptional radius 10 already exceeds R(19)=9.

## Trace and cyclic norm

For a signed integral determinant-one matrix K reducing to εI modulo n with ε=±1, write K=εI+nX. Determinants give tr K≡2ε mod n². A hyperbolic K therefore has |tr K|≥n²−2 and spectral radius ρ(K)≥n²−3. The noncentral elliptic possibilities |tr K|<2 are excluded for n≥3. A noncentral parabolic is projectively conjugate to Tᵐ; primitive nilpotent coordinates imply n divides m. In detail, U Tᵐ U⁻¹−I is m times an integer matrix whose entries generate the unit ideal (conjugate E₁₂ by U∈SL₂ℤ). Projective cyclically reduced syllable length of Tᵐ is 2|m| in C₂*C₃ with t=sr. Each metric letter contributes at most two syllables and conjugacy preserves the intrinsic cyclic syllable length. Thus every such word costs at least n. For n≥21, n>2R(n); one can start from α^(21/2)>21 and use √α>22/21 for induction.

The Euclidean norm of Tᵏ is λ(k)=(k+√(k²+4))/2 for k≥0. For a circular spelling of a hyperbolic K, group consecutive translations and let each such block pay for the following rotation. Cyclic permutation conjugates the product, preserving its eigenvalues. Since λ(k)≤α^(k+1), one gets the **cyclic** bound ρ(K)≤α^ℓ for a word of length ℓ, with no multiplicative endpoint loss. In particular a signed lift has the same bound.

There is a uniform factor 101/100 in this bound for every circular spelling that fails any of the following conditions:

1. Every translation block consists of three identical letters.
2. Exactly one rotation separates consecutive translation blocks.
3. Consecutive triples alternate signs.

Indeed, λ(k)<(100/101)α^(k+1) for k=1,2,4. Rational certificates are α>337/250, λ(1)<1619/1000, λ(2)<2415/1000, λ(4)<4237/1000; the three substitutions are direct integer inequalities. For k≥4 the ratio λ(k+1)/λ(k)≤(k+1)/k≤5/4<α, since λ(k)/k decreases. Cancellation inside a length-three block lowers the norm to λ(1), and additional rotation letters cost a factor α each. Finally two adjacent equal-sign good triples give a product conjugate up to orthogonal sign reflections to (T³S)². Its Frobenius norm is √83, strictly smaller than (100/101)α⁸. Two such blocks are grouped before applying submultiplicativity. These estimates prove the stated uniform gap. Equality can occur only for cyclic shifts of repetitions of the eight-letter projective pattern W=t t t s t⁻¹ t⁻¹ t⁻¹ s.

## All-level rigidity at R(n)

A collision of distinct integral vertices in the radius-R(n) ball yields a nontrivial principal element with a spelling of length ℓ≤2R(n), by concatenating a spelling and the inverse of the other. It cannot be elliptic or parabolic for n≥21. Hence the total multiplicative slack of its spelling is at most

    α^ℓ / ρ(K) ≤ n²/(n²−3) ≤ 441/438 < 101/100.

Every block must be extremal, so the spelling is a cyclic shift of Wᵏ. Also ℓ=2R(n): shortening by one more letter costs a factor α, already greater than the allowed bound. Thus R(n)=4k and K is projectively conjugate to Bᵏ. Its absolute trace is β^(2k)+β^(−2k). In particular n≥βᵏ.

If k is even, write k=2j. Then Lⱼ=βᵏ+β^(−k) is integral and tr Bᵏ=Lⱼ²−2. The smaller positive candidate tr Bᵏ−2=Lⱼ²−4 is strictly below β^(2k)≤n²; thus n² must divide Lⱼ². Since βᵏ≤n≤Lⱼ<βᵏ+1, one gets n=Lⱼ. If k is odd, the field norm of β equals −1, and V=βᵏ−β^(−k) is an integer. Then n≥V+1, whereas tr Bᵏ±2 equal V² and V²+4. Both are positive and smaller than n² for V≥2. This case is impossible.

Conversely, for n=Lⱼ, Cayley--Hamilton gives B^(2j)=LⱼBʲ−I≡−I mod n and tr B^(2j)=n²−2. Its spectral radius is exactly α^(16j), so no shorter word can realize a hyperbolic principal element at this level. The parabolic bound is larger. The actual cyclic word W^(2j) realizes the principal projective element with length 16j; reversing one chosen S sign gives −B^(2j) in the signed principal kernel at the same length. Finally α^(8j)<Lⱼ=α^(8j)+α^(−8j)<α^(8j+1) for j≥1. This proves the systole assertion and the precise first radius.

For 3≤n≤20 the parabolic Tⁿ gives a principal relation of length n. A hyperbolic relation of length ≤n−1 would give n²−3≤α^(n−1), disallowed in this finite interval by (27/20)^(n−1)<n²−3. Elliptics and shorter parabolics have already been excluded. At n=2 a direct check settles length one. If the shortest kernel length is m, reduction is injective on the ball of radius ⌈m/2⌉−1 and fails on the next ball by splitting a shortest relation in two. Every sphere projects onto the corresponding finite sphere, so the first ball discrepancy is a strict sphere-size loss.

## Exact multiplicity

At n=Lⱼ, write r=8j. In any colliding pair all integral endpoints have exact length r. A pair involving an endpoint of length ≤r−1 would have produced a relation shorter than 2r. The witness concatenation must be extremal and its length exactly 2r. In every one of the eight rotations, both length-r halves are the same repeated projective pattern. Thus the only possible projective pair is Cᵢʲ and Cᵢ⁻ʲ, where Cᵢ is the integral matrix of the corresponding cyclically shifted eight-letter block with positive trace. In order around the block these matrices are

    (10,3;3,1), (7,9;3,4), (4,9;3,7), (1,3;3,10),
    (10,−3;−3,1), (7,−9;−3,4), (4,−9;−3,7), (1,−3;−3,10).

Their inverses occur in reverse order, pairing indices i and 7−i for i=0,…,7. They have trace 11 and are distinct. Their j-th powers stay pairwise distinct even projectively: Cᵢʲ=UⱼCᵢ−Uⱼ₋₁I, U₀=0,U₁=1,Uⱼ₊₁=11Uⱼ−Uⱼ₋₁, with Uⱼ>0 and all traces Lⱼ>0. Every listed pair actually collides since Cᵢ^(2j)≡−I. No third integral endpoint can join a pair: the equality case of its two shortest spellings forces the partner to be the displayed inverse. Their image distances remain exactly r. The eight projective half-words therefore give four two-element fibers, and precisely four lost vertices. Upstairs, Cᵢʲ and −Cᵢ⁻ʲ are identified, as are −Cᵢʲ and Cᵢ⁻ʲ. Replacing a rotation by the opposite sign within each half realizes both lifts at length r. Signs of one integral endpoint remain distinct modulo n. This gives eight two-element signed fibers.

At n=119 the exact unmodified W03 full-group enumerator was rerun. Signed integral g₁₆=10336 becomes 10328 and projective h₁₆=5168 becomes 5164. All earlier spheres agree. The actual group has 1,645,056 elements. Physical integer checks of all eight rotations, their inverse pairs, powers and reductions, including 59 exceptional levels up to j=60, are preserved in geometry/exact_systoles.js (7d47fe7e6ff39ee46e0565f840804ecf7c32a5b8) and geometry/exact-systole-integer-witnesses.json (12d6a9a7c74c97e1b564a4e44c70acce2012b83e).

This is an exact original-marked-group result at the beginning of congruence collisions. The location and monotonicity of all later middle spheres remain separate questions.
