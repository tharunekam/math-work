# The sixth physical window: arbitrary remote masks through 13R/3

We continue [FifthPhysicalWindow.md](FifthPhysicalWindow.md), which uses the original odd-cardinality adjacent problem of @kamijyojapan as its application. Write R=min T, M=2^R and n=|T|; W is the sum of all exceptional exponents past the first window. No restriction on the remote tail or the ordinary set is used in the necessary inequality.

**Full first window.** Assume [R,2R)⊆T. Let s_t,s_u,s_v,s_w count the one-runs separately in the next four exceptional windows of width R. Set p₄=7 for R≡1 mod 3, 5 otherwise, and p₅=22,24,23,23 according as R≡0,1,2,3 mod 4. Then

    W ≥ [43/12 + 3p₄/8 + 11p₅/120] R²
           − O(R[(1+s_t)(1+s_t+s_u)+s_v+s_w]) − log₂((n+2)!).

The constant in brackets is at least 299/40. Consequently no family of collisions can have R→∞, T⊆[R,13R/3), and (1+s_t)(1+s_t+s_u)+s_v=o(R). This includes arbitrary supports in the remote windows with all their run counts o(√R). In fact any fixed upper ratio below √(379/20)≈4.353 suffices for every residue class of R: the largest possible remote area through βR is (β²−4)R²/2+O(R), and n=O(R) there. At β=13/3 the strict area margin is 31/360. The earlier complete-interval result need not assume sparse high runs for its one special shape; here all locations after the mandatory first window can vary.

There is also an unrestricted first-window result: the [5R,6R) ordinary word pays at least five times the exceptional area of [R,R+⌊R/5⌋), up to O(Rs⁴), where s=1 plus the number of exceptional runs in the first five windows. Its contribution is additional to, not in place of, the earlier whole-window, first-third and fourth-word credits. Neither statement is a complete registered H1 or H2 proof.

## Exact inverse moment through this precision

Write X=Σ_{e∈T}2^{e−R}, Y=3X, S*=Σ_{e∈S}2^{e−R}; use the previous spread operators σ,κ,λ and write μ for spreading a bit to five times its original position. Let y=Y mod M, z=(⌊Y/M⌋−3X²−6σX+σY) mod M, and V=σ(y)+M²σ(z). Then σ(S*)≡V mod M⁴, κ(S*)≡κ(Y) mod M³, λ(S*)≡λ(Y) mod M⁴, since S*=Y mod M. These precisions suffice in the corresponding Newton polynomials: their first appearances after dividing the moment identity by M are at powers M,M²,M³. At the next coefficient μ(S*)≡μ(Y) mod M suffices.

Here is a reproducible coefficient formula. Denote by a,c,e,g the spreads σX,κX,λX,μX, and by b,d,f,h the quantities V,κY,λY,μY. Starting with S₀=3X, write S*≡Σ_{j=0}⁴ M^j S_j mod M⁵. The coefficients S₁,S₂,S₃ are the polynomials B,C,E₀ in the preceding paper with b replacing every σY, *without* the explicit carry difference. In these variables they are

    S₁=−3X²−6a+b,
    S₂=X³+6aX+20c+3bX−2d,
    S₃=9a²−90e+6bX²−12dX−6ab−b²+6f.

The next coefficient is

    S₄=9a²X−180ac−90eX+504g+10bX³−42dX²−30abX
         +54fX+24ad+20bc+10bd−9b²X−24h.

These signs can be checked without expansion by hand. For degree k=1,...,5 use k!e_k expressed as the ordinary Newton polynomial N_k; the fifth is s⁵−10s³b+15sb²+20s²d−20bd−30sf+24h. The corresponding exceptional polynomial has factor binom(k+2,2). Equating coefficients from lowest to highest gives each S_j linearly, with unit coefficient. The executable reconstructs all five symbolically before testing any examples.

## Factor 31 before imposing any motif

For the last word use j=0,...,R−1, measuring from 4R in S* or 5R in physical exponent coordinates. The only terms with denominator 31 in the rational-endpoint expansion are 504μ(X)−24μ(Y). Every other denominator divides 315. In particular, the low part σ(y) of b has denominator 3 on an endpoint. Its new part M²σ(z) has denominator at most 15 by the finite period-two representation from the previous paper. This new part can enter the claimed precision only in S₁, or linearly in 3bX in S₂. In S₃ it would start at 5R in S*, beyond the tested positions; in S₄ even the unshifted b can appear only twice. All products with the earlier spreads therefore have denominator dividing 3²·5·7=315. The combined denominator divides 9765=315·31, which divides 2⁶⁰−1.

Using endpoint sums for μ, the numerator with denominator 31 in a partial phase reduces modulo 31, up to a common unit, to

    −504 X_{⌊j/5⌋}+24 Y_{⌊j/5⌋}.

Indeed 32^i≡1 mod31. Its values for input bits 10,01,11 are all nonzero. Among the 9,450 possible residues modulo 9765 with numerator nonzero mod 31, the least population of a sixty-bit period is 12. This small finite calculation is performed literally by taking the multiple of (2⁶⁰−1)/9765 for every residue. Thus every protected phase has density ≥1/5. Throughout the whole word there are O(s⁴) bounded endpoint atoms: with unshifted b the largest product bX³ has four endpoint factors, and the shifted σ(z) has an O(s²)-atom expansion and occurs at most linearly times X. The established geometric transient bound and period-60 discrepancy apply on every suffix. This proves the stated five-times weighted credit since each low mark contributes five positions with average physical weight at least 5(R+j) in its group before multiplying by 1/5.

## Exact phase up to a free seventh

Now take the full initial window. Write t for the next exceptional word. As in the preceding paper z≡3t−10/3 mod M. Its required spread is the fixed rational σ(−10/3)=−196/15 plus O(1+s_t) **integer** endpoint terms; this congruence also covers the present precision because σ(z) is needed only through 2R bits. In a long constant interval of t, extend that bit with an integer of magnitude ≤2^b from its last boundary b. Adding three times that integer to −10/3 can change its nonintegral tail only within O(1) places beyond b. The finitely many resulting bit differences give the integer spread corrections.

At positions 4R+j in S*, away from a bounded initial interval, the partial phase therefore lies in the following fixed class modulo (1/7)ℤ:

    A_R = (94/7)M² − (79892/315)M³ + (8696684/3255)M⁴.

For detail, the part Mσ(y) is already complete and integral. The contribution M³σ(z) has the fixed residue just given. All terms in M²S₂ not involving the shifted part of b are integral or have the fixed residue 94/7 from the two low κ tails; the shifted 3bX contributes −3σ(−10/3)M⁴ modulo integers here because only the initial −1 portion of X has yet started. In M³S₃ the shifted b has not yet started. The terms in (σX)σ(y) and σ(y)² can see only the initial fixed low endpoints: a remote spread endpoint alone would shift by at least 2R. All other nonintegral variability in S₃ can be charged to (1/7)ℤ, from XκY; even a cut partway through those endpoint products is allowed. The fixed low value of S₃ before inserting M³σ(z) is −75776/315. Finally M⁴S₄ is evaluated entirely in the initial signed tails X=−1, Y=−3 and b=σ(−3). Their higher spreads include μ(−1)=−1/31 and μ(−3)=−993/31. Substituting in S₄ gives 8569088/3255; adding −3σ(−10/3)=196/5 gives 8696684/3255. Truncating the finite low-endpoint corrections before they all start costs at most an absolute number of bits (j<20 suffices for R large).

Enumerate R mod 60 and the seven possible shifts k/7. The sixty-bit period numerator is −(2⁶⁰−1)(A_R+k/7) modulo 2⁶⁰−1, which is integral. The minimum population over k=0,...,6 is exactly 22,24,23,23 by R mod 4. The shifts include all possible partial phases, even if some are never realized by an actual tail. A rotation preserves population. This both strengthens the rough general lower bound 12 and makes the analysis independent of the remote locations.

## Complexity and area

Inside the tested five relative words, S₄ sees only low endpoints. S₃ can see at most one remote endpoint in its products in this precision, because its available range is less than 2R; its shifted b does not enter. In S₂ a cubic term can see two remote endpoints only if both are in t, since its available range is less than 3R. The shifted σ(z) in 3bX is multiplied only by the low part of X. In S₁ the quadratic X² can see two remote endpoints from t, or one from t and one from u, but not two from u. Other spread terms and the initial Y are linear. Each remote stream contributes O(1+s_i) endpoints even when tripled, as the carry is confined to O(1) bits past each boundary when the original bit is constant. This bounds the total atom count by O((1+s_t)(1+s_t+s_u)+s_v+s_w). The geometric summation of transient errors works with that count; all denominators and all individual coefficient magnitudes are bounded absolute constants.

The previously verified windows contribute (43/12+3p₄/8)R² in the full case, before their stated errors. The new window at [5R,6R) has mean physical weight (11/2)R, adding at least 11p₅R²/120. The leading factorial comparison proves the inequality. The six-window recurrence was tested on 540 literal exceptional masks by greedy ordinary decoding of 33,361 marks. A separate endpoint filter rebuilt all fractional atoms in 126 full-window cases and checked the class modulo 1/7 at 3,213 positions; all 420 phase possibilities are recorded as 60 rows of seven comparisons in the companion receipt. This is an ordinary mathematical extension, not a new official checker decision.
