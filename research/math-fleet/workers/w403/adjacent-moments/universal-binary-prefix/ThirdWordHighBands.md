# An arbitrarily populated short band in the second forced word cannot collide

Let T be an exceptional support in the narrow window [R,2R), with least exponent R. Write x for its normalized odd mask. If an ordinary S gives the same moment, denote its first three forced R-bit words, starting at positions R, 2R and 3R, by y, z and v. For the original W403 adjacent-support problem of @kamijyojapan, the following is a necessary restriction on **every** possible equality.

Suppose z=2^e w with w positive and odd, e≥6, e<R, 2(e−1)≥R, and d=R−e. If d≥4096 and the bit length b of w is at most d/24, equality is impossible for any finite ordinary S, with no parity or height assumption. Arbitrarily many positions in this band may be selected; the estimate does not depend on their pattern or population. For the original odd-cardinality setting the same implication holds at every d: when d<4096 the two-word inverse forces |T|≤d+3 and the previously proved [hundred-million narrow theorem](../leading-term/hundred-million/HundredMillion.md) already applies. This excludes a family of output shapes; it does not prove the full registered H2.

More generally every asymptotic family with d→∞ and limsup b/d<1/16 is excluded by the same argument. The exact one-mark case at all heights, and the uniform projection statements, were established separately in [ConditionalUpperWords.md](ConditionalUpperWords.md).

## Force the inverse and extract an actual third word

Let M=2^R, s=e−1, t=2s−R≥0. As in [SecondWordInjection.md](SecondWordInjection.md), let σ spread bit i to position 2i, and F(X)=−3X²−6σ(X)+σ(3X). Since z≡F(x)+floor(3x/M), F(x)≡0 mod4 and z≡0 mod4, the top carry is zero: y=3x<M. Also F(7)=0. The residue classes modulo 8 separate the two odd classes modulo 4, and the exact derivative valuation on the resulting class gives v₂(x−7)=e−1=s. Therefore

    x=7+2^s a,   3x=21+3·2^s a,   a≡−w/21 mod 2^d.

Indeed the blocks in the displayed x and 3x concatenate (s≥5), so F(x)=−42·2^s a+2^(2s)F(a). Reduction modulo M proves the last congruence. The integer a is positive odd and a<(2/3)2^d by 3x<M, hence is the least nonnegative residue of ξ=−w/21. Write C=(21a+w)/2^d. As w<2^d, 1≤C≤14.

Let e_j(X) denote the jth elementary symmetric sum of the dyadic weights of the set bits of X. Modulo M⁴ the literal moments are
W₃(T)=1+3Mx+12M²e₂(x)+60M³e₃(x) and
W₁(S)=1+My+M²(z+2e₂(y))+M³(v+2yz+6e₃(y)).
Here 12e₂(x)−2e₂(3x)=F(x). The fixed low blocks have e₂(7)=14, e₃(7)=8, e₂(21)=84 and e₃(21)=64. All quadratic terms in the variable block vanish modulo M because 2s≥R. Substitution gives exactly

    v ≡ 96−C+2^t F(a)−2^s(672a+84w)                (mod M).

The d consecutive bits of v beginning at t are thus the low d bits of F(ξ)+floor((96−C)/2^t): t+d=s−1, and congruence of a and ξ modulo 2^d implies congruence of F modulo 2^d. All denominators here are odd. We ignore the other ordinary bits, whose area can only help.

## A finite exact calculation controlling all w, not just small w

For an odd-denominator rational u write ρ(u) for the population density of its eventual 2-adic binary period. To compute that period write u=N/D, emit N mod 2 and replace N by (N−D·bit)/2 until a state repeats. In computing σ(u), sum the finite initial prefix in base four and the repeating part as a geometric series with denominator 1−4^period. Thus every calculation below is rational arithmetic.

It suffices to compute the 147 residue classes of w. Increasing w by 147 changes ξ by −7 and 3ξ by −21. Their bits agree eventually, so their σ-values change by integers: for noninteger rationals this follows from the unique settled representative of each numerator residue in (−D,0), and for negative integers both streams are eventually all ones. The change in −3ξ² is 42ξ−147=−2w−147, also integral. All computed F(ξ) are nonintegers. Adding the bounded integer carry to F(ξ) therefore does not change its eventual period. This proves that the following finite table exhausts every arbitrarily large w. Entries are population/period of each exact periodic word, not raw sample frequencies.

| ρ(ξ) | ρ(3ξ) | ρ(F(ξ)) | Number of classes modulo 147 |
|---:|---:|---:|---:|
| 2/6 | 1/3 | 41/84 | 42 |
| 1/3 | 2/3 | 20/42 | 21 |
| 4/6 | 2/3 | 41/84 | 42 |
| 1/2 | 1 | 1/4 | 14 |
| 2/3 | 1/3 | 23/42 | 21 |
| 1 | 1 | 1/2 | 7 |

In particular, putting Δ=ρ(3ξ)−ρ(ξ), the quantity 2min(Δ,0)+3ρ(F(ξ)) is always at least 3/4. The unfavorable first-word population case Δ=−1/3 is offset by third-word density 23/42.

## Uniform transient and area estimates

Let H=b+5. For a reduced noninteger N/D the digit state after H steps, divided by D, lies between −1−|N/D|2^(−H) and |N/D|2^(−H)+2^(−H). More directly it is (u−(u mod 2^H))/2^H, so once 2^H>D(|u|+1), this reduced state lies strictly in (−1,0), hence on its periodic orbit. For a negative integer the analogous settled state is −1. As |ξ|, |3ξ|<w and their denominators divide 21, H suffices for both. Their periods are ≤6. The real size of σ(u) on either stream is ≤4^H/3: the nonnegative base-four prefix and the negative periodic geometric tail separately have magnitudes at most 4^H/3. Thus |F(ξ)+floor((96−C)/2^t)|≤4·4^H; the minor additive constant is absorbed by H≥6. The finite rational table verifies every denominator divides 28,665. Therefore H₂=2H+18 suffices for the third-word bits to settle, and their periods are ≤84.

The high input a and the first d high bits of 3a have respective densities ρ(ξ) and ρ(3ξ) apart from their initial H bits; any extra high bit of 3a can be omitted. In any prefix of either stream the population differs from density times its length by at most H+6. Partial summation against the weights R+s+j (j=0,…,d−1, all <2R) bounds the error in their area **difference** by 6R(H+6): the last weight plus the variation is <3R, and the two prefix errors sum to at most 2(H+6). The fixed 7↦21 blocks already have nonnegative area difference. Consequently the first-word minus input area is ≥2Rd·min(Δ,0)−6R(H+6).

The d exhibited third-word positions have weights at least 3R, so supply area ≥3R(dρ(F(ξ))−H₂−84). Adding both inequalities, and ignoring the second word's nonnegative area, gives

    ΣS−ΣT ≥ R(3d/4−12b−402).

When b≤d/24 and d≥4096, the right side is ≥R(d/4−402)>Rd/8. Since R≥2d+2 and log₂(d+5)≤d/16, this exceeds (d+5)log₂(d+5). Now |T|≤d+3, W₁(S)≥2^(ΣS), and W₃(T)<(|T|+2)! 2^(ΣT), a contradiction. The strict asymptotic ratio follows because 3/4−12 limsup b/d>0 and log d=o(R).

The standalone replay computed all 147 rational classes, their exact shift by 147, their denominators and all six listed density profiles. Independently it constructed the literal two discrete moments and greedily recovered the first three output words for 2,027 compatible examples through R=22; every coefficient and every claimed slice of v agreed. All 14 possible values of C were exercised. These are arithmetic and source-level proofs; there is no new registered kernel verdict in this packet.
