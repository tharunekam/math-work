# The fifth physical window and a protected ninth-denominator phase

We work with the same original W403 equality W₁(S)=W₃(T), positive exponent convention, as [TwoForcedWordArea.md](TwoForcedWordArea.md). This paper adds the next ordinary window [4R,5R) to that proof. The higher-order calculation detects every sufficiently long initial interval of exceptional marks. For a completely occupied first window it has an exact density depending on R mod 3, independent of the positions of all subsequent exceptional marks.

**Full-window consequence.** Suppose [R,2R)⊆T and R=min T. Set W=Σ_{t∈T,t≥2R}t, n=|T|. Let s_t,s_u,s_v count the runs of exceptional marks separately in [2R,3R), [3R,4R), [4R,5R). Then

    W ≥ (131/24 + (3/4)·1_{R≡1 mod 3})R²
         − O(R[1+s_t²+s_u+s_v]) − log₂((n+2)!).

There is no restriction on T beyond 5R, or on the size and location of ordinary marks. In particular, for R≡1 mod 3, a collision with T⊆[R,4R) cannot have s_t=o(√R) and s_u=o(R) as R→∞. The high-window positions may otherwise be arbitrary. This extends a complete-interval shape in a different direction; it does not close the general wide or narrow residual. For all residues analogous asymptotic exclusion holds up to any fixed upper ratio below √(179/12)≈3.862; in the special residue class it holds below √(197/12)≈4.052.

## Coefficient identity

Let M=2^R, X=Σ_{t∈T}2^{t−R}, Y=3X and S*=Σ_{e∈S}2^{e−R}. The least ordinary bit equals the least exceptional bit. Write σ,κ,λ for spreading a bit j to 2j,3j,4j, respectively. Then

    S* ≡ Y + MB + M²C + M³E  (mod M⁴)
    B = −3X²−6σX+σY,
    C = X³+6XσX+3XσY+20κX−2κY,
    E = 9(σX)²−90λX+6X²σY−6σXσY−(σY)²−12XκY+6λY
         + σ(z)−σ(⌊Y/M⌋),

where z=(⌊Y/M⌋+B) mod M is the ordinary mask on [2R,3R). Thus only known original input is needed on the right. Each equality for B,C,E is a choice of an integer representative within the combined congruence.

For a derivation write S*=Y+MB+M²C+M³E modulo M⁴ and compare rising-factorial moments through degree four, after dividing by M. The ordinary cubic Newton polynomial is s³−3sσ(s)+2κ(s). The quartic is N₄(s)=s⁴−6s²σ(s)+3σ(s)²+8sκ(s)−6λ(s). The exceptional factors are respectively 3,6,10,15 times the ordinary elementary-Newton polynomials of degrees 1,2,3,4. Because S*=Y mod M, κ(S*)=κ(Y) mod M³, but σ(S*) agrees with σ(Y) only mod M². The missing term at fourth order is exactly M² times Δ=σ(⌊S*/M⌋)−σ(⌊Y/M⌋) in σ(S*)−σ(Y); replace its first argument by z in the required precision. Comparing gives

    E=15N₄(X)−N₄(Y)−B²−2Y C−3Y²B+3Bσ(Y)+Δ mod M.

Expansion yields the formula above. The pure X⁴ coefficient vanishes. In the combined expression one may replace Mσ(Y) in MB by Mσ(Y mod M) and delete −M³σ(⌊Y/M⌋); these two high terms cancel exactly. Other occurrences of σ(Y) in C and E are unchanged.

## Which positions retain the factor nine?

Truncate X at 4R bits, which does not change the claimed precision. Let s be one plus its number of one-runs, and ΔY_i=Y_i−Y_{i−1}, Y_{−1}=0. For every j∈[0,R) form the integer

    H_j=Σ_{2(a+b)≤j} ΔY_a ΔY_b.

Let G consist of the j with H_j≠0 mod 3. The additional ordinary window contributes at least

    (1/6) Σ_{j∈G}(4R+j) − O(Rs³).                          (1)

This lower bound can be added to the two earlier forced windows, without counting any ordinary mark twice.

To prove (1), expand finite one-runs as signed endpoint powers, a spread of order d as endpoint powers divided by 2^d−1. The only term with denominator divisible by 9 in the combined expression is −M³(σY)². The other polynomial terms have denominators dividing 105. There is a point to check for σ(z): expanding all its possible one-runs directly could cost O(R) even for very simple input. Its unspread bits are given by ⌊Y/M⌋+B mod M, an endpoint expansion of O(s²) terms whose denominators divide 3. In each cell the ensuing word has settled period dividing 2 following an initial transient. All transient lengths combined are O(s²), by the geometric summation of coefficient masses over successive anchors used in the earlier paper. Each finite period-two segment has an exact spread represented by its two endpoint powers with bounded coefficients of denominator dividing 4²−1=15; its exceptional transient digits are individual integer atoms. Therefore σ(z) too has a bounded-coefficient O(s²)-atom expansion, with no factor 9 in its denominator.

Throughout the combined expression there are O(s³) atoms of bounded magnitudes and denominators dividing 315; the cubic endpoint products attain the largest combinatorial count. At relative position 3R+j in S*, multiply the partial phase by 315 and reduce mod 3. The surviving term is −35 M³ Σ_{2(a+b)≤j}ΔY_aΔY_b4^{a+b}, which is congruent to M³ H_j mod 3. Thus a nonzero signature forces exact third-adic denominator valuation 2. Every relevant period divides 12 since 315|2¹²−1. Its twelve-bit cycle numerator is a multiple of 13, because 4095/315=13, and is nonzero at a protected position. A number with a single binary one cannot be divisible by 13. This gives density at least 2/12 in each protected phase. The sum of all transient lengths and partial-period errors is O(s³) on every suffix, and physical weights are at most 5R, proving (1).

If X begins with L≥2 ones, then below position L the bits of Y agree with the signed integer −3. The ordinary generating function of its initial transitions agrees there with 1−z+z². The successive partial sums of its square are 1,−1,2,0,1,1,... . Hence among 0≤j<min(2L,R) all positions belong to G except possibly j=6,7. This conclusion is independent of every higher input digit.

## The exact full-window phase

Suppose X≡−1 mod M. Write t for the normalized exceptional mask on [2R,3R), so ⌊Y/M⌋≡3t+2 mod M. On the required low word the canonical signed inputs may be taken as X=−1, Y=−3. Their spreads give B≡−16/3 mod M and therefore

    z≡3t−10/3 mod M.

All additions here are ordinary binary arithmetic on residues of odd-denominator rationals. The low z digits agree with the fixed rational −10/3 outside O(1+s_t) carry positions. On any constant-bit interval of t begun at b, extend that bit indefinitely. The extended t is an integer of magnitude ≤2^b. Both −10/3 and −10/3 plus three times that integer settle to the same signed division numerator by b+O(1), since their denominator is the nontrivial 3 and the numerator residues agree. Upcoming input bits do not affect this local comparison. In σ(z), this leaves a constant rational σ(−10/3)=−196/15 and O(1+s_t) **integral** correction atoms throughout the necessary precision; truncation above position R is harmless.

For positions 3R+j in S* with 16≤j<R and R sufficiently large, the only nonintegral coefficient from the M² term is

    20κ(−1)−2κ(−3)=94/7 .

This uses the fact that the relevant κ positions lie below the next exceptional window; the other two spread coefficients in C are divisible by 3. The M term's σ(Y mod M) is already complete and integral here. In the M³ term all factors except σ(z) use only the initial −1 and −3 stream tails. The needed values are

    σ(−1)=−1/3,  σ(−3)=−13/3,  κ(−3)=−57/7,
    λ(−1)=−1/15, λ(−3)=−241/15, σ(−10/3)=−196/15.

Substitution into the simplified E, after the exact cancellation of −σ(⌊Y/M⌋), gives −79892/315. Terms such as integer powers still have varying endpoint contributions, but their partial phases are integral and cannot change the rational residue class. The bounded initial allowance j<16 ensures that all finite low-endpoint corrections entering these rational constants have started. Thus the absolute fourth-word partial phase modulo integers is

    M²·94/7−M³·79892/315.

Its twelve-bit cycle at alignment zero is the residue of −13(4230M²−79892M³) modulo 4095. For R mod 12 in increasing order from 0 through 11 these words are 806,1183,689,3172,3731,598,2444,2002,3146,2353,1274,1417. They have seven ones for R≡1 mod3 and five otherwise. Rotation between cells does not change their populations.

For this application count the endpoint terms more closely. The M³ polynomial is evaluated entirely below R and has just the finitely many low endpoints of −1,−3. The M² cubic can use at most one remote endpoint in the tested range: two such endpoints would start no earlier than 4R in S*, outside the calculation. Likewise its products Xσ(X), Xσ(Y) contain at most one remote ordinary-position endpoint; a remote spread endpoint alone already adds at least 2R. The M term's X² can use two remote endpoints only from the first remote window t. The Y term can see all three remote windows linearly. The spread of z has its O(1+s_t) errors just proved. Therefore the complete atom count and the resulting period error are O(1+s_t²+s_u+s_v), in both this and the previous windows. Integer atoms starting simultaneously may be kept separate; geometric transient accounting remains valid.

With full x, the earlier two subsequent ordinary words have ideal densities 1/2 and 2/3 respectively, outside the same controlled endpoint errors. Their weighted contribution is (43/12)R²+O(R) before these errors. The next window has mean physical weight (9/2)R and the just proved density 5/12 or 7/12, adding respectively (15/8)R² or (21/8)R². The first ordinary/exceptional words already agree except boundedly many marks. The leading moment comparison completes the stated bound. For T⊆[R,4R) one has W≤6R²+O(R), while in the special residue the lower leading coefficient is 149/24>6.

The companion exact integer program decodes 972 literal targets through 5R, checking 57,448 ordinary marks, 26,730 quadratic signatures, and 10,573 long-prefix identities. It independently reconstructs the nonintegral partial phases on 198 full-window examples, verifying all 8,019 tested aligned residues. These are ordinary research results for @kamijyojapan's registered parent, not an official adjudication of its unbounded residual.
