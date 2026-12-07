# Arbitrary edits and remote marks in the original exceptional support

This is a structural obstruction for the original W403 equality of @kamijyojapan. It concerns the bits of the exceptional input itself. It permits unrestricted remote marks, changes at arbitrary positions of its low part, and an ordinary set of arbitrary cardinality and height.

Use positive exponent coordinates, so W_d(T)=Σ_{I⊆T}(d)^{rising}_{|I|}2^{ΣI}. Suppose W₁(S)=W₃(T) and R=min T. Let x be the finite binary mask of T∩[R,2R), shifted down by R; m=bitlength(x)≤R. Compare its first m bits with a repeated odd r-bit motif A, truncated at m: q=−A/X, X=2^r−1. Let E be the set of differing positions, h=|E|, b=|T∩[2R,3R)| and Z=Σ_{t∈T,t≥2R}t/R. In particular b≤Z/2. No bound is imposed on max T.

**Conclusion.** For each fixed motif in the classes below, every collision satisfies

    m = O_r((h+1)² + Z + log(m+2)).

Thus in the narrow case, a sufficiently long colliding mask must have at least a constant times √m arbitrarily located errors. In the general case, o(√m) errors force remote exponent sum at least a constant times Rm. If the differing positions have bounded additive doubling |E+E|≤Lh, the stronger narrow lower bound is Ω_{r,L}(m/log(m+2)). These are necessary conditions, not an unrestricted exclusion. They apply without the odd-cardinality and adjacency assumptions, hence also to the registered problem where these are imposed.

The conclusions apply to:

1. Every motif with J=X/gcd(X,3A²)≥3. Use its least period to maximize this criterion. In reduced form q=−a/x₀, x₀>3, the only possible exception is when the largest prime ℓ|x₀ satisfies ℓ^{2vℓ(x₀)}|2^{ℓ−1}−1. In particular, there is no period bound for motifs with largest denominator prime below 1093.
2. Every motif of period at most 100, including the degenerate constant and alternating motifs. This is asymptotic in m with edits; the separate [PeriodicExceptionalSupports.md](PeriodicExceptionalSupports.md) establishes the all-height unedited result for r≤25 using the earlier hundred-million bound.
3. More generally, the explicit finite phase test for J=1 in the last section applies at every period. It does not require finding a changed support or any bound on its height.

## Actual forced words, and an explicit inequality

The first two ordinary R-bit masks after the common least mark have y≡3x and z≡F(x)+g+3t modulo M=2^R, where g=⌊3x/M⌋, t is the exceptional mask on [2R,3R) shifted down by 2R, F(q)=−3q²−6σ(q)+σ(3q), and σ sends bit i to position 2i. To derive this, reduce the literal equality modulo M³: exceptional singletons contribute 3Mx+3M²t, ordinary singletons My+M²z, and the two pair contributions are 12M² e₂(weights(x)) and 2M² e₂(weights(y)). Use twice the elementary-symmetric identity 2e₂=x²−σ(x); y²≡9x² and σ(y)≡σ(3x) mod M. Still higher input positions disappear at this modulus. On the first m bits one can replace x by q+H, H=Σ_{b₀∈E} ε_{b₀}2^{b₀}, where each sign represents a literal flip. All lower word congruences are exact.

Write θ=popcount(A)/r, δ=density(3q)−θ, τ≤(J−1)/(2J), B_r(τ)=Σ_{j<τr}(τr−j)binom(r,j), and C_τ=2τ+δ+min(0,τ+δ). If J≥3 put

    K=1+(r+5)h+h(h+1)/2+b.
    m C_τ ≤ K[6 B_r(τ)+3τ(7r+45)] + 2h(r+5)+3r+4
             + Z + log₂((|T|+2)!)/R.                         (1)

The inequality is useful when C_τ>0. At τ=1/3 one has C_τ≥1/r: for a full cyclic period, a positive one-bit population loss under tripling needs at least one input zero before another loss, and density(3q)≥1/r. Thus −δ≤min(θ−1/r,1−θ)≤1/2−1/(2r). Both 2τ+δ and 3τ+2δ then meet the asserted bound (r≥3 whenever J≥3). When δ≥0 one can take τ=1/(2r), for which B_r=1/2, C_τ≥1/r. If Z≤m, then |T|≤m+Z/2≤3m/2 and the factorial term divided by R is O(log(m+2)); if Z>m the asymptotic conclusion is immediate.

For the leading comparison, the largest ordinary term gives W₁(S)≥2^{ΣS}. On the exceptional side complementary elementary symmetric terms give W₃(T)=2^{ΣT} (n+2)! A_{n+2}/2, n=|T|. Here A_{n+2}=Σ_j e_j((2^{-s})_{s∈T})/(n+2)^{falling}_j<2: distinct positive exponents give reciprocal mass <1, and for j≥1 the denominator ≥n+2≥3. Thus ΣS−ΣT<log₂((n+2)!). Other ordinary positions omitted in the estimates below only improve the lower bound.

## Why distant binary carries are under control

First assume 3q is nonintegral. The bits of 3(q+H) and 3q can differ only on the union of [b₀,b₀+r+4) for b₀∈E. Indeed, just before the next edit, keep only the edits at or before the last position b₀. The corresponding integer H_low satisfies |H_low|<2^{b₀+1}; at a position at least b₀+r+4 both signed dyadic-division numerators for denominator X have reached the representatives strictly between −X and 0. They represent the same residue modulo X because their original numerators differed by a multiple of X; the residue is nonzero by nonintegrality. Later edits do not affect these lower bits. Let D be the actual differing set, with corresponding signs η_s, so |D|≤(r+4)h.

The precise perturbation formula is

    F(q+H)−F(q) = −6qH−3H²−6Σ_{b₀∈E}ε_{b₀}4^{b₀}+Σ_{s∈D}η_s4^s.

Group the diagonal of H² with the neighboring same-position spread term. Including g in the baseline and the b terms of 3t, this gives fewer than K rational dyadic summands c_u 2^u, each with |c_u|≤9 and denominator dividing X. A term affects no position below u. Between successive distinct anchors, the required bits agree with those of the fixed partial rational phase containing exactly the terms already started. Several terms may have the same anchor; no disjointness is assumed.

Write B=X(X+2). As proved in the periodic-support paper, den F(q) divides B², is ≤BX, and its quotient by its gcd with B equals J. All these properties persist under adding any rational with denominator dividing X, because every prime valuation strictly exceeding its valuation in B persists. Denote the current reduced denominator by D₀. The periodic signed states at spacings 2r form the whole J-element coset modulo D₀/J, because 2^{−2r}≡1−B mod D₀. Distinct states in this coset cannot have the same next r bits: their difference has the form kD₀/J, 0<|k|<J<2^r. This holds separately for the first and second halves of every 2r-bit block list. In each complete list the mean density is at least (J−1)/(2J), since the sorted coset representatives alternate parity in every coordinate. In a partial list each half-list can fall below τ times its length by at most B_r(τ), the total deficit of all r-bit words. The last incomplete block costs ≤2rτ.

At a cell starting at j put w_j=Σ_{u≤j}|c_u|2^{u−j}, summing individual atoms. For each u its contributions over all distinct integer starts sum to at most 2|c_u|; hence Σ_j w_j≤18K. The baseline rational has absolute value <2^{2r+6}; every partial denominator is ≤BX<2^{3r}. Signed long division thus enters its periodic state by j+5r+8+ceil(log₂(1+w_j)). Since log₂(1+w)≤2w, all discarded transients together cost ≤(5r+45)K positions. This bound is valid for every suffix/subinterval too. With ≤K cells the third stream on any interval has at least τ times its length minus K[2B_r(τ)+τ(7r+45)] ones. Summing weighted suffixes multiplies the deficit by at most 3R.

The two original streams differ from the unedited comparison in at most h+(r+4)h positions, of weights ≤2R each. Linear-stream discrepancy of the unedited periodic inputs costs at most R(3r+4): the nonintegral tripled stream settles by r+2 and each fully periodic word has absolute interval discrepancy ≤r/4. The ideal signed area per position divided by R is 2τ+δ+(i/R)(τ+δ)≥C_τ. All remote exceptional exponents cost ZR, and the unoccupied interval after m in the low exceptional word costs nothing. This proves (1).

There is a useful sharpening. Let s be the number of distinct anchors including 0. Then

    s ≤ 1+ (r+5)h + |E+E| + b.

Concavity bounds the total logarithmic portion of the transient count by s log₂(1+18K/s) plus s for ceiling. Thus the K[...] third-word error in (1) may instead be replaced by

    s[6 B_r(τ)+3τ(7r+9+log₂(1+18K/s))].

For a fixed allowed motif in the narrow case and |E+E|≤Lh, this is O_{r,L}((h+1)log(h+2)). The same anchor count works in the elementary exceptional phases below (changing the linear-in-h constants); therefore the stated bounded-doubling corollary holds in all three classes. No assumption of an equal spacing or a bound on the gaps between edits is used.

## Least period and the prime condition

Write q=−a/x₀ in lowest terms, with x₀ odd and r=ord_{x₀}(2) when x₀>1. Since A=aX/x₀, J=1 is equivalent to x₀²|3X. Let ℓ be the largest prime divisor of x₀ and e its multiplicity. Put s=ord_ℓ(2), d=vℓ(2^s−1). The binomial expansion for odd ℓ gives ord_{ℓ^e}(2)=sℓ^{max(0,e−d)}. Orders of powers of smaller primes have no factor ℓ, by Euler's totient bound and divisibility. Taking the least common multiple shows vℓ(2^r−1)=d+max(0,e−d)=max(d,e). For ℓ=3 we have d=1, so x₀²|3X requires e=1. For ℓ≥5 that divisibility requires d≥2e, equivalently ℓ^{2e}|2^{ℓ−1}−1. The replay verifies by modular exponentiation that 1093 is the first prime with 2^{ℓ−1}≡1 mod ℓ². No assertion is needed about primes above it.

The replay also certifies that the only primes whose squares divide any of 2^j−1 for 1≤j≤100 are 3,5,7. For each j divide out trial primes until p³ exceeds the remaining cofactor or the sieve cutoff 2,000,000 is reached. In the former case at most two prime factors remain, so an integer square is the only possible unreported repeated factor. If the cutoff is reached with a larger cofactor, use one of six exact coprime factorizations and repeat the test on the factors, or use a recursively verified prime certificate: an element of order p−1 modulo p, proved using the prime factorization of p−1, forces p to be prime. In total 2,420,883 trial divisions and 13 prime certificates above the cutoff suffice. Neither 5 nor 7 has the required Wieferich congruence. Thus choosing the least period covers all nondegenerate motifs of any advertised period ≤100; the integral degeneracies are treated below. This extends the asymptotic edited-support conclusion; it does not change the independently established all-height cutoff 25 for unedited supports.

## When the extra denominator has disappeared

For J=1 and nonintegral 3q the carry and atom argument is unchanged. Its only nonintegral added coefficients come from −6qH; put L=den(6q). The full period of each partial phase divides 2r. At zero alignment the possible cyclic word numerators modulo B are exactly among the L residues of −B F(q) modulo B/L. Later alignments merely rotate their 2r bits. If any residue is zero take the conservative density zero. Thus we can use as τ the minimum binary population in that list divided by 2r, replacing the partial-list discrepancy by a per-cell O(r) period error. Positive C_τ gives the same theorem. Among all 69 J=1 representations up to r=36 there are 15 with nonintegral 3q. Their exact minimum C_τ is 13/20. The remaining 54 yield just q=−1 and q=−1/3.

For q=−1 all literal flips remove ones, so every partial tripled integer is strictly negative. Consequently carry damage is still localized, now because the two signed integer tails both consist of ones. Here F(q)=−16/3, every correction is integral, and every partial third phase has settled density 1/2. The first two words have density difference zero before the edits.

For q=−1/3, the unedited exceptional stream alternates. A positive edit can temporarily replace an infinite tail of ones in its triple by zeros; we retain this sign exactly. At index i put Y_i=1 if −1+3Σ_{b₀≤i}ε_{b₀}2^{b₀}<0, and zero otherwise. Away from ≤O(h+1) positions adjacent to edit anchors, the actual tripled bit equals Y_i, since an integer of absolute size <3·2^{b₀+1}+1 has settled to its sign beyond b₀+4. With Y_{−1}=0 the exact spread is therefore

    σ(3q+3H)=−(1/3)Σ_j (Y_j−Y_{j−1})4^j + Σ_{bad i}(y_i−Y_i)4^i.

In F the unchanging baseline −3q²−6σ(q)=1/15, and all remaining polynomial and input-spread corrections are integers (in particular −6q=2). Terms of 3t are also integral. A partial phase at i therefore equals 1/15−Y_{floor(i/2)}/3 modulo integers. These two rational classes have settled period 4, with three or one ones respectively. Refining cells also at the first-stream sign changes costs just O(h+1) more anchors. The total weighted discrepancy, including the edited input and the alternating comparison, is O(R[(h+1)²+b]); the concavity refinement likewise applies. What remains in units R per index is

    1+i/(4R)+(1+i/R)Y_i−(1+i/(2R))Y_{floor(i/2)}.

Pairing 2j,2j+1 gives a sum ≥m/2−1/8, uniformly for every sign history: for m=2k the worst lower value is k−k/(4R), and m=2k+1 gives at least k+1. This proves the claim with no assumption that the edits preserve the sign of the triple.

## Replay and scope

The executable independently forms rational digit spreads and checks 1,992 perturbed inputs, 62,420 partial phases and 5,976 literal finite truncations. It tests the two integral cases on another 700 inputs, including 32,212 partial-residue evaluations, and decodes 216 actual finite W₃ targets with remote exceptional marks by greedy W₁ inversion modulo 2^{3R}. The latter produced 3,015 ordinary marks in the three tested words. The finite phase table is regenerated from integer arithmetic. These are checks of the displayed identities and finite cases; the unbounded conclusions use the proofs above. This ordinary research does not close either registered residual or constitute an official adjudication.
