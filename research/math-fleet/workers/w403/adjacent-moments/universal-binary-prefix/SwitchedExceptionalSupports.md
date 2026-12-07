# Arbitrary switches between periodic exceptional motifs

Consider the original W403 equality for @kamijyojapan's exceptional/ordinary sets, with positive exponents. We permit any exceptional marks beyond the low window. Let R=min T and m be the occupied span of its first window [R,2R), measured from R, so 1≤m≤R. Let Z=Σ_{t∈T,t≥2R}t/R. Suppose the m bits in this first window consist of s consecutive intervals; on interval j their globally aligned value at position i is digit (i mod r) of a motif A_j between 1 and X=2^r−1 inclusive. Only the first motif needs its lowest bit set. The cuts may be adjacent or arbitrarily far apart; their residues modulo r are unrestricted. The last motif may end at any marked bit.

**Theorem.** Fix a prime ℓ|X with ℓ≥5 or v₃(X)≥2 when ℓ=3. If all the A_j have the same nonzero residue modulo ℓ, every collision satisfies

    m = O_r(s² + Z + log(m+2)).

In particular a narrow collision of occupied length m needs Ω_r(√m) switches. In the original non-narrow problem, o(√m) switches instead require remote exceptional exponent sum Ω_r(Rm). The ordinary cardinality and height are unrestricted. For r=4, for example, the motifs with numerical values 1,6,11 (in their fixed global alignment) may be switched at any positions. They need not have the same density, spacing or internal run structure. Already one long switch can change a positive fraction of the whole exceptional mask, outside the small-Hamming-error conclusion of [EditedPeriodicSupports.md](EditedPeriodicSupports.md).

We give a stronger criterion in terms of an explicit quadratic sum, allowing unrelated nonzero motif residues. These ordinary mathematical obstructions are not an official resolution of either unrestricted registered residual.

## Rational tail representation

Let the cuts be b₀=0<b₁<...<b_{s−1}. Extend the last motif indefinitely after m temporarily. Write q_j=−A_j/X and T_b(q)=(q−(q mod 2^b))/2^b, using the nonnegative prefix residue. These are purely periodic binary rationals, and each T_b(q) has absolute value at most 1. The full switched infinite input is

    Q=Σ_{j=0}^{s−1}2^{b_j} a_j/X,
    a₀=−A₀,   a_j=X[T_{b_j}(q_j)−T_{b_j}(q_{j−1})]  (j≥1).

This follows by telescoping the actual tail replacements. All a_j are integers of magnitude ≤X. Also 2^{b_j}a_j≡A_{j−1}−A_j mod X. The first m digits of the finite original input therefore agree with Q. This formula uses globally aligned motifs; the numerical motif can be rotated first if specified relative to its local cut.

Let y_j=−C_j/X, C_j=1+((3A_j−1) mod X), be the purely periodic comparison after tripling on cell j. In the prime-protected case 3q_j is nonintegral. The actual bits of 3Q agree with y_j throughout that cell except at possibly its first r+4 positions. Indeed, up to the next cut, Q is q_j plus an integer of absolute value <2^{b_j} (subtraction of its two prior lower prefixes). The initial numerator difference of 3Q and y_j is thus a multiple of X; after b_j+r+4 bits the two signed division states have settled to the same representative strictly between −X and 0. Future cuts cannot affect these digits. This gives O(rs) literal error bits in total, also including the initial comparison. The same observation holds whenever 3q_j is nonintegral, without prime protection.

The spread σ(Q) is σ(q₀) plus the s−1 spread-tail replacements at positions 2b_j. Their rational coefficients have denominator dividing B=2^{2r}−1=X(X+2); magnitude is at most 1 because the pure tails are bounded. Similarly express σ(3Q) as the switched spreads of y_j plus its O(rs) literal error powers. Next expand −3Q² using the s diagonal terms at 2b_j and the cross terms at b_i+b_j. The exact F(Q)=−3Q²−6σ(Q)+σ(3Q) is therefore a sum of O(rs+s²) bounded-coefficient, nonnegative-anchor rational dyadic summands. Their denominators divide BX. If b=|T∩[2R,3R)|, the exact ordinary second word gains the integer carry g and 3·mask(T∩[2R,3R)), contributing at most 1+b further summands, as in the edited-support proof. For i<m the forced ordinary word is exactly the partial sum through position i modulo 2^{i+1}.

## The quadratic sum surviving at each partial phase

For an integer position i≥0 define

    Γ_i = Σ_{b_u+b_v≤i} 2^{b_u+b_v} a_u a_v,

with ordered pairs (u,v), including the initial pair. All terms in the partial F phase except −3Γ_i/X² have denominator dividing B. Consequently, if its reduced denominator is D_i, then

    D_i | BX,     D_i/gcd(D_i,B) = X/gcd(X,3Γ_i).

Indeed gcd(X,X+2)=1, and cancellation by a fraction of denominator dividing B cannot affect valuations strictly exceeding those in B. This identity is valid independently of the remote marks, any rounding of cuts, or a period-phase shift within the cell. Γ_i changes only at sums of two starting positions. With the displayed common nonzero residue all a_j for j≥1 are multiples of ℓ, so Γ_i≡a₀²≠0 mod ℓ. Its lift J_i=D_i/gcd(D_i,B) is at least ℓ^{vℓ(X)−vℓ(3)}≥3.

Define bad length L_bad as the number of positions i<m with X|3Γ_i. Even without a common-residue prime, **provided each 3q_j is nonintegral**, the argument gives the stronger test

    m/r ≤ L_bad + O_r(s²+b) + Z + log₂((|T|+2)!)/R.        (1)

This test uses only the cut sums, the motifs, and remote mass. For example, a single switch a→c at position b yields the three successive Γ residues mod X: a², a(2c−a), c², separated at b and 2b (discard intervals beyond m). More generally the indicator of a bad interval is just one modular quadratic calculation. In the protected case L_bad=0 for every arrangement of cuts.

## Area proof

On any good rational phase J_i≥3, the periodic comparison from [PeriodicExceptionalSupports.md](PeriodicExceptionalSupports.md) gives third-stream density at least 1/3, bounded interval deficit depending only on r. For instance the full period divides 2rJ_i≤2rX. The transient is uniformly bounded in aggregate even when many previous anchors have large exponents: at each distinct starting position j sum the archimedean masses w_j=Σ_{u≤j}|c_u|2^{u−j}. Every summand contributes at most twice its absolute coefficient to Σ_j w_j. Since D_i≤BX, the signed state settles by j+O(r)+ceil(log₂(1+w_j)). All O_r(s²+b) summands are bounded in coefficient and there are no more cells than anchors (we may also include input cuts), so the sum of discarded transients is O_r(s²+b). Thus on every suffix of [0,m) the third stream contains at least one-third of its good positions, minus O_r(s²+b). Summation by parts with weights 2R+i≤3R costs O_r(R(s²+b)). The loss from using no ideal third contribution on the bad positions instead of 1/3 costs at most RL_bad.

Let δ_j be the density of y_j minus the density of q_j. In the tripling carry automaton a positive input-population loss forces at least one zero input bit before another loss; the settled y_j has at least one marked bit per r-cycle. Therefore −δ_j≤min(popcount(A_j)/r−1/r,1−popcount(A_j)/r)≤1/2−1/(2r). The two literal linear streams have weighted area difference relative to their ideals O_r(Rs), using bounded discrepancy per motif and the O(rs) disturbed tripled bits. With third target 1/3 the signed ideal at position i in units R is

    2/3+δ_j+(i/R)(1/3+δ_j) ≥ 1/r.

This uses r≥3 in the prime-protected criterion, and in the more general test use r≥3 explicitly. Add the lower areas, subtract ZR for remote exceptional marks, and use the necessary leading comparison ΣS−ΣT<log₂((|T|+2)!) from the companion proof. This gives (1). When Z≤m, |T|≤3m/2 and R≥m absorb the logarithmic term into O(log(m+2)); otherwise Z itself already gives the conclusion.

A sharper count applies to structured cut positions. Write C={b₀,...,b_{s−1}}. The number k of distinct phase anchors is at most |C+C|+O_r(s)+b, including all triple/spread corrections and the input cuts. The coefficients of all individual atoms have bounded absolute value, and their number is O_r(s²+b). Applying concavity as in the edited-support proof bounds the total transient/discrepancy by O_r(k[1+log₂(1+(s²+b)/k)]). In particular, for narrow masks with |C+C|≤L s and the prime condition, every collision requires Ω_{r,L}(m/log(m+2)) motif pieces. This covers, for example, independently chosen allowed motifs on a regular grid of cut positions, even though the sequence of motif choices itself can be completely nonperiodic. If the whole grid is present, a grid spacing growing faster than log m is impossible along colliding supports.

The exact integer replay constructs 3,584 literal finite switched inputs, including 12,343 arbitrary cuts. It independently spreads the full rational input and its triple, reconstructs 20,725 affected linear bits, and verifies the quadratic denominator formula at all 58,727 partial phases. Another independent replay without the residue-class restriction tests 3,746 masks and the formula at all 61,523 phases, including 214 genuinely bad phases. The asymptotic statements follow from the proof, not from the size of this test.
