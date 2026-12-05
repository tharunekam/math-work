# A finite integer certificate against a full unit-cubic row

There is no n-term increasing nonnegative integer B₃ row with aᵢ≤i³ for every one-based rank when n=65⁸¹⁹². This proof uses finite sums and rational arithmetic. Its horizon is substantially larger than the separate smoothing estimate in `ExplicitUnitCubicHorizon.md`. This construction supplies a scalar certificate based on 161 geometric offsets for an elementary Lean implementation. The full combinatorial reduction below has mathematical verification; its complete Lean formalization is in progress.

## Averaging over consecutive integers

For any finite weighted B₃ row select a subset of ranks with nonnegative weights wᵢ. Let n bound the number of selected ranks. For each ordered pair define its weight Vᵢⱼ=wᵢ²+wⱼ². Define F(s) as the sum of Vᵢⱼ over selected ordered pairs with aᵢ+aⱼ=s. Fix a positive integer H, and let P(t)=Σ₀≤ᵤ<ᴴ F(t+u) for all integers t.

The energy ΣₜP(t)² is a sum over ordered quadruples, with a quadruple of displacement d=(aᵢ+aⱼ)−(aₖ+aₗ) counted (H−|d|)₊ times. For primitive quadruples the two sides share no value. At every fixed displacement each of the four fixed-coordinate marginals has multiplicity at most two by the B₃ argument in `WeightedQuarticTangents.md`. The elementary inequality

    (a²+b²)(c²+e²) ≤ a⁴+b⁴+c⁴+e⁴

therefore bounds the primitive weight at any single displacement by 8Σwᵢ⁴. It follows by applying 2xy≤x²+y² twice, or by summing the four squares (a²−c²)², (a²−e²)², (b²−c²)² and (b²−e²)² and dividing by two. Summing (H−|d|)₊ over all integer d gives exactly H². There are at most 4n³ nonprimitive quadruples, since one of four cross-side coordinate equalities fixes one entry and the row is injective. If wᵢ≤W then each nonprimitive quadruple has weight at most 4W⁴. We obtain

    ΣₜP(t)² ≤ 8H²Σwᵢ⁴ + 16H n³ W⁴.                                      (1)

Suppose g(t)≥0 is nonincreasing for t≥1−H, with finite support there. For every selected pair,

    Σ₀≤ᵤ<ᴴ g(aᵢ+aⱼ−u) ≥ H g(i³+j³).

This uses aᵢ+aⱼ≤i³+j³ and aᵢ+aⱼ−u≥1−H. After multiplying by the pair weights and applying finite Cauchy-Schwarz to ΣₜP(t)g(t), we get

    (Σᵢ,ⱼ Vᵢⱼ g(i³+j³))² ≤ [8Σwᵢ⁴ + 16 n³W⁴/H] Σₜg(t)².                  (2)

The sums in (1) and (2) are finite. The one-sided averaging avoids an approximation error in the decreasing test.

## Exact geometric choices

Take A=65, B=64, q=A/B, J=2048, n=A⁴ᴶ. Define Kⱼ=n q⁻⁴ʲ and Tⱼ=n³ q⁻¹²ʲ for 0≤j≤J. These are integers because Kⱼ=A⁴⁽ᴶ⁻ʲ⁾B⁴ʲ and Tⱼ=Kⱼ³. Put H=Tⱼ at j=J, so H=B¹²ᴶ. Use only ranks in Kⱼ₊₁<i≤Kⱼ for 0≤j<J, and assign wᵢ=qʲ on that bin. Ranks up to Kⱼ at j=J are omitted, including from the pair sums. Let W=qᴶ, a=1−q⁻⁴ and c=1−q⁻¹².

Each rank bin has exactly n a q⁻⁴ʲ members, so Σwᵢ⁴=nJa. Since B⁴≥A³, we have H≥n²q⁴ᴶ, and 16n³W⁴/H≤16n.

Put g(t)=q⁶ᵏ for Tₖ₊₁<t≤Tₖ and 0≤k<J. On the lowest interval 1−H≤t≤Tⱼ at j=J put g(t)=q⁶ᴶ. Set it zero above T₀ and below 1−H. The lowest interval has exactly 2H integer sites. Every other bin has n³ c q⁻¹²ᵏ sites. Therefore

    Σₜg(t)² = n³(Jc+2).

## Pair contributions by rank-bin offset

For d=0,…,160, set s(d)=4 for d=0,1; 3 for d=2,3,4; 2 for d=5,…,8; and 1 thereafter. Direct exact arithmetic gives

    1+q⁻¹²ᵈ ≤ q¹²ˢ⁽ᵈ⁾.                                                     (3)

For one vertex in rank bin j and one in bin j+d, their model cube sum is at most Tⱼ(1+q⁻¹²ᵈ). If j≥s(d), (3) bounds this by Tⱼ₋ₛ₍𝒹₎, so the test g is at least q⁶⁽ʲ⁻ˢ⁽ᵈ⁾⁾. Multiplying the two bin sizes, the pair weight q²ʲ+q²⁽ʲ⁺ᵈ⁾, and this test gives

    n² a² (q⁻⁴ᵈ+q⁻²ᵈ) q⁻⁶ˢ⁽ᵈ⁾.

The powers of j cancel exactly. There are J−d−s(d) possible j, and m₀=1, m𝒹=2 for d>0 account for both orders. The d=0 contribution includes the repeated pair i=j, as required. Keeping these 161 disjoint offset classes gives the lower bound n²a²U in (2), where

    U=Σ₀≤𝒹≤₁₆₀ m𝒹 [J−d−s(d)] (q⁻⁴ᵈ+q⁻²ᵈ) q⁻⁶ˢ⁽ᵈ⁾.

Canceling n⁴ in (2) would force

    a⁴ U² ≤ (8Ja+16)(Jc+2).                                                (4)

## Terminal integer separation

Use E=664 and Z=AᴱU. For each d, let x=4d+6s(d), y=2d+6s(d). Both are at most E. Each summand of Z is the integer

    m𝒹 [J−d−s(d)] [Bˣ Aᴱ⁻ˣ+Bʸ Aᴱ⁻ʸ].

Multiplying (4) by A¹⁶⁺²ᴱ gives an entirely integer inequality. Its left side is (A⁴−B⁴)⁴Z²; its right side is

    A²ᴱ [8J(A⁴−B⁴)+16A⁴] [J(A¹²−B¹²)+2A¹²].

The left side exceeds the right side by more than seven percent. The reported ratio margin in parts per million is the integer floor of 10⁶ times their difference divided by the right side, namely 71759. The left side has 8113 binary digits. This contradicts (4).

Run `node verify_unit_geometric_scalar.mjs` to check all 161 instances of (3), the safe exponent bounds, H's required base inequality, and the final strict comparison. `UnitGeometricScalar.lean` supplies the matching kernel-checkable scalar source, including the indexed soundness theorem for every d≤160. A pinned kernel receipt is pending for this source. The finite smoothing argument and bin-count identities above remain to be compiled together as a single all-row Lean theorem. The exact value of the last realizable unit-cubic rank is unknown.

## A uniform rank shell and logarithmic frequency

The same terminal comparison proves more: its exact sides satisfy 107·upper<100·lower. Fix any positive integer t and write p=107, s=100, N=stn. Use the scaled rank endpoints K′ⱼ=stKⱼ and value endpoints T′ⱼ=p s²t³Tⱼ=(p/s)(K′ⱼ)³, with H′=T′ⱼ at j=J. All endpoints remain integers and H′≥N²q⁴ᴶ. If all selected ranks obey s·aᵢ≤p·i³, the rank and pair lower counts in the preceding proof scale using N in place of n. The model test sum remains at least N²a²U. The second moment of g now equals (p/s)N³(Jc+2), while the bracket from (1) is at most N(8Ja+16). For every pair of selected ranks in bins j and j+d the integer bound aᵢ+aₗ≤T′ⱼ+T′ⱼ₊𝒹 follows by multiplication by s. Applying the same one-sided test directly to these integer bin caps would give 100·lower≤107·upper. The new scalar comparison excludes this.

Therefore every B₃ row extending to rank 100t·65⁸¹⁹² contains a rank i in

    100t·64⁸¹⁹² < i ≤ 100t·65⁸¹⁹²

such that 100aᵢ>107i³. This is a finite shell statement with no hypotheses at the omitted small ranks. It proves limsup aᵢ/i³≥107/100 for every infinite B₃ sequence by sending t to infinity. The independent pair-dependent continuum argument gives a larger threshold.

For all sufficiently large integer m, take t=ceil(m/(100·64⁸¹⁹²)) and λ=(65/64)⁸¹⁹². The witness falls between m and 2λm. Monotonicity of the row and the exact inequality 106·1001³≤107·1000³ imply that every rank j from i through floor(1001i/1000) satisfies 100aⱼ>106j³. Hence each multiplicative block [m,4λm] contains a run occupying asymptotic logarithmic length at least log(1001/1000). Consecutive such blocks give a lower logarithmic density at least log(1001/1000)/log(4λ) for ranks with 100aⱼ>106j³. This last deduction uses the usual logarithmic density normalized by log X.
