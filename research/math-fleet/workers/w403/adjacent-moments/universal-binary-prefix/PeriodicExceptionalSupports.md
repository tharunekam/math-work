# Periodic *exceptional supports* in the original narrow problem

This statement is directly about the exceptional set T from @kamijyojapan's W403 reduction. There is **no hypothesis on the second forced word**. Let R=min T and T⊆[R,2R). Write x=Σ_(t∈T)2^(t−R), m=bitlength(x)≤R, n=|T|. Suppose the m low bits of x agree with a repeated r-bit word A, 1≤A≤X=2^r−1, A odd. The last block may be truncated at any marked position, and there may be arbitrarily many zero bits between that last mark and 2R. Prefix agreement is exactly x≡q mod 2^m for the 2-adic rational q=−A/X. Set J=X/gcd(X,3A²).

* For **every r≤25 and every such A**, narrow equality is impossible at every height in the original odd-cardinality problem. The proof beyond the previously closed n≤100,000,001 range does not need parity restrictions.
* At every r, if J≥3, equality is impossible whenever n≥100(r+1)²·2^(H₂(1/3)r), where H₂(p)=−p log₂p−(1−p)log₂(1−p). This covers all but at most (√(3X)+1)/2 odd choices of A at each r. Explicit binomial-tail tests below are often much better.
* If cyclic multiplication by three does not decrease the block population and J≥3, an occupied span m≥1000(r+1)² suffices, with no fixed period ceiling. A strict population increase suffices irrespective of J. The population after cyclic multiplication is that of 1+((3A−1) mod X), so residue zero is the all-one word.
* The remaining exceptional case J=1 is a single elementary square-divisibility condition X|3A²; its 69 masks over r≤36 have explicit strictly positive full phases, hence also exclude sufficiently many repeats at each of those periods.

For fixed r these conclusions can give extremely large bounds; the finite all-height result through 25 uses the actual earlier [hundred-million theorem](../leading-term/hundred-million/HundredMillion.md). The results do not exclude arbitrary nonperiodic masks. Earlier repeated-run theorems cover their own geometric families including at varying period, and are not superseded by an unrestricted H2 proof here.

## Forced-word and rational normalization

As in [SecondWordInjection.md](SecondWordInjection.md), the first two ordinary R-bit masks are y≡3x and z≡F(x)+c modulo 2^R, c=floor(3x/2^R)∈{0,1,2}, F(x)=−3x²−6σ(x)+σ(3x) and σ spreads bit i to 2i. On [0,m) these bits agree with 3q and F(q)+c. Outside it there is no exceptional mark, so no area need be subtracted. Put θ=popcount(A)/r, u=density(3q), δ=u−θ. The 2-adic word for q is purely periodic; 3q has period dividing r after at most r+2 initial bits, because the signed long-division numerator starts at −3A and falls into [−X,0] by that position. Since 3q is negative, its settled density u≥1/r, including a negative integer's all-one tail. Also |θm−n|≤r.

Let B=2^(2r)−1=X(X+2). The spreads of q and 3q have denominators dividing B. The remaining summand in F is −3A²/X². For D=den F(q) in lowest terms, the elementary denominator comparison gives D/gcd(D,B)=X/gcd(X,3A²)=J, using gcd(X,X+2)=1. In particular D|B² and D≤BX. As |σ(q)|≤1/3 and |σ(3q)|≤4^(r+2)/3 (split its initial r+2 base-four digits from its negative periodic tail), the absolute numerator of F(q)+c is <2^(5r+8). Thus its signed states have settled by 5r+8.

For J≥3, D>1, and the settled states are units modulo D. Every 2r shifts multiply a state by (1+B)^−1≡1−B mod D. This cycles through the whole J-element coset modulo D/J. In their signed representatives the consecutive members of the sorted coset alternate parity, since D/J is odd. The third density ρ is at least (J−1)/(2J), and the period divides 2rJ. This is the same denominator mechanism as [RepeatedSecondWordBlocks.md](RepeatedSecondWordBlocks.md), now for the actual exceptional mask rather than a high prescribed ordinary word.

The ideal signed area at i, in units R, is 2ρ+δ+(i/R)(ρ+δ), so a uniform lower credit is C=2ρ+δ+min(0,ρ+δ). In multiplication by three, a positive loss x_i−y_i=1 enters carry 2; before another positive loss the carry must leave 2, requiring an input zero. On a periodic cycle positive losses therefore number no more than zero input digits. They also number no more than one input digits. In particular −δ=θ−u≤min(θ−1/r,1−θ)≤1/2−1/(2r). It follows that C≥1/5 when J≥5, and C≥1/r when J=3 (then r≥3). Also C≥θ−3/(2J): the first part is ≥θ−1/J by −δ≤1−θ, and the possible negative last part is ≥−1/(2J) by −δ≤1/2. Where θ−3/(2J) is positive and J>100r, this yields Cm≥(197/200)(n−r), since θ≥1/r.

The absolute prefix count discrepancy of a settled period-p word is ≤p/4 by the complementary-interval bound pρ(1−ρ). Accounting for the quoted initial digits, summation by parts gives the simple lower area bound R[Cm−(2rJ+25r+40)]. For example one may bound each first-stream discrepancy with multiplier ≤3R and the third with multiplier ≤4R; the third alone then costs ≤R[2rJ+4(5r+8)], and the other two cost ≤R[4.5r+6]. The weaker joint budget displayed above is sufficient.

## Distinct block words make the one-sided error much smaller

Fix a target τ≤(J−1)/(2J), and let

    B_r(τ)=Σ_(0≤j<τr) (τr−j) binom(r,j).

In any J successive settled blocks of length 2r, the J first r-bit words are distinct, and the J second halves are distinct as well. Indeed the states at the start of each half run through a coset modulo D/J, so distinct signed representatives differ by hD/J with 0<|h|<J. If their next r bits agreed, that difference would be a multiple of 2^r since D is odd. This is impossible because J≤X<2^r and D/J is odd. The same argument works at any chosen starting alignment.

Consequently the total shortfall below τr ones in one list of such distinct halves is at most B_r(τ), even for a partial list. Given any interval in the third word, first discard an initial transient of ≤5r+8 bits, then complete cycles of J blocks (which meet the target), and consider the remaining list of complete blocks and a terminal remainder of <2r bits. The count is at least τ times the whole length minus 2B_r(τ)+τ(7r+8), where the phrase “minus” applies to the whole sum of these two costs. The inequality holds for every suffix too. Writing an increasing positive weight as its initial value plus unit increments and summing suffixes shows that replacing the third bits by the ideal target costs ≤3R[2B_r(τ)+τ(7r+8)]. The two linear streams together cost ≤R(3r+4) using endpoint weight ≤2R on each discrepancy. For τ≤1/2 we may therefore use total error R[6B_r(τ)+14r+16].

For τ≤(r−1)/(2r), the ideal lower coefficient divided by θ is ≥2(3rτ−r+1)/(r+1). To see this, use δ≥−min(θ−1/r,1−θ) in 2τ+δ+min(0,τ+δ). After dividing by θ the two linear pieces on the left of θ₀=(1+1/r)/2 are decreasing and those on the right increasing (τ≤1/2). At θ₀ the displayed expression results. Apply only when its lower bound is positive.

For J≥3 take τ=1/3. This gives the lower area in units R

    2(n−r)/(r+1) − 6B_r(1/3) − 14r − 16.

Here 6B_r(1/3)≤2r·2^(H₂(1/3)r) by the usual binomial generating function estimate at ratio 1/2. At n≥100(r+1)²2^(H₂(1/3)r) the surplus exceeds 2 log₂(n+2): this holds directly at the threshold, and the positive linear term thereafter grows faster. Since R≥m≥n, this beats the possible factorial cost (n+2)log₂(n+2). For the polynomial bound with δ≥0 instead use τ=1/(2r), giving B_r(τ)=1/2 from the sole zero word and ideal credit ≥1/r. Thus m/r−14r−19>2 log₂(m+2) for m≥1000(r+1)². For δ>0 one may discard the entire second ordinary word and use δ≥1/r directly from the first pair. The exception count follows because X|3A² forces A to be an odd multiple of the least square-divisibility step, of size ≥√(X/3).

## The all-height calculation

It suffices to take n≥100,000,002. For r≤36 and J=1 enumerate the odd multiples of the least b with X/gcd(X,3)|b², obtained by halving its prime valuations upward. There are exactly 69 across these 36 periods. Every exact full phase is nonintegral, and the minimum C is 13/20, including all permissible integer shifts c. For r≤25 and 3≤J≤100r the simple full-period estimate with C≥1/(r+5) and error ≤200r²+25r+40 suffices. If J>100r and r≤22 use C m≥(197/200)(n−r), J≤X/gcd(X,3), and the previous simple period bound. If J>100r and r=23,24,25, respectively take τr=11,10,9 in the distinct-halves bound. These targets do not exceed the true density when J>100r.

All 25 resulting exact rational cutoff comparisons are recorded in the companion output. The most conservative overall margin is 16,038,342/5 units R at the lower population threshold. All relevant lower bounds thereafter grow linearly in n with slope at least 1/(r+5), hence dominate 2 log₂(n+2). This contradicts the leading moment comparison. In the registered odd problem n≤100,000,001 is already covered by the cited verified result at 72a453c6a74ed6cc9a339d49e28269f95e7636b5.

Besides the analytic and divisor computations, the replay checks 498 actual rational orbits, 130,590 distinct-block steps, and 1,494 literal finite truncations. This is an ordinary mathematical result, not a complete proof of the registered unrestricted statement or an official adjudication.
