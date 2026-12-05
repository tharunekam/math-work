# A uniform odd-cycle improvement to the variance-one shell obstruction

Let A be a nonnegative integer B₃ set. Suppose cY^(1/3)≤|A∩[0,Y]|≤CY^(1/3) for all sufficiently large real Y (changing c,C to absorb floors). There exist γ>0, η>0, J₀, W₀ depending only on c,C with the following property. Fix κ>0 and a common integer bin width W≥W₀. Consider pairwise disjoint integer shell intervals [T,T+M), M=JW, with J≥J₀, M sufficiently large, T>ηM. Let n_j count any selected subset of A in the jth bin, q=Σn_j, Q=Σn_j², and δ=JQ/q²−1. At most O_{c,C,κ}(1) such intervals can satisfy BOTH q≥κM^(1/3) and δ≤1+γ. All constants are independent of W and the locations and lengths of the shells. The proof is finite and requires no stationary tangent, Fourier decay hypothesis, or additive relation assumption on the anchors.

## A uniform smoothing estimate for early anchors

Choose 0<e<1/2 small so Ce^(1/3)≤c/2. For a large Y take the bulk anchors B=A∩[eY,Y], size m≥(c/2)Y^(1/3), and the distinguished anchors X=A∩[eY/12,Y/12], size comparable to Y^(1/3) with constants c,C. Both have size O(Y^(1/3)). They may overlap.

Write K=max(1,24/(c/2)³). Take δ₀=min(1/8,1/(32K)), and define ρ by ρ³=(1+cos(2πδ₀))/2, so 0<ρ<1. Choose once and for all an integer k≥3 such that

    K ρ^(2k−6) ≤ 1/(256πk).

Suppose 16k≤W≤min(Y/3,eY/48). Form the probability measure ν by adding independent uniform [0,L] noise to a uniform random bulk anchor, with L=W/(16k)≥1. Its support lies in [0,2Y]. The probability density F of ν*ν*ν has support in [0,6Y] and is everywhere bounded by K/Y: an integer triple sum has probability at most 6/m³ by B₃, the three-noise density is at most 1/L and supported on [0,3L], and an interval of length 3L meets at most 3L+1 integers.

Use the Fourier convention exp(−2πitx). For any |t|≥1/Y and phase θ, the subset of [0,6Y] where the distance of ty−θ to the nearest integer is ≤δ₀ has length at most (6Y|t|+2)2δ₀/|t|≤16δ₀Y. Its F-mass is at most 1/2. Projecting the Fourier integral onto its own phase gives |F̂(t)|≤(1+cos(2πδ₀))/2. Thus |ν̂(t)|≤ρ uniformly on |t|≥1/Y. Also Plancherel gives ∫|ν̂|⁶=∫F²≤K/Y.

Let g_k be the density of the sum of k independent ν-samples minus k more. Its Fourier transform |ν̂|^(2k) is integrable, so g_k has a continuous representative by Fourier inversion. For |u|≤Y/6 the real Fourier kernel cos(2πtu) is at least 1/2 on |t|≤1/Y. On |t|≤τ=1/(32πkY) the support bound gives |ν̂(t)−1|≤4πY|t|≤1/(8k); hence |ν̂(t)|^(2k)≥3/4 by Bernoulli. The low-frequency integral in the inversion for g_k(u) contributes at least 3τ/4. The absolute high-frequency contribution is at most ρ^(2k−6)∫|ν̂|⁶≤1/(256πkY). In particular,

    g_k(u) ≥ 1/(128πkY) whenever |u|≤Y/6.                       (1)

These constants depend only on c,C. The high power removes the need for any uniform continuity modulus of a triple-convolution autocorrelation.

## Many disjoint odd circuits at the chosen bin width

For each x∈X integrate (1) over (x−W/4,x+W/4), within [−Y/6,Y/6]. Positive and negative noise totals are both in [0,kL], so removing the noise changes the signed sum by at most kL=W/16. The probability for an ordered tuple of 2k original bulk anchors to satisfy |Σ_i b_i−Σ_i c_i−x|<W is therefore at least W/(256πkY). The tuple family, including x as a coordinate, has at least |X|m^(2k)W/(256πkY) members.

For a fixed value in the distinguished slot, choose freely 2k−3 bulk slots leaving three on the same side. Their ordered sum lies in an interval meeting at most 2W+1 integers, so B₃ gives at most 6(2W+1)m^(2k−3) tuples. For a fixed value in any bulk slot, choose x and 2k−4 other bulk slots, leaving three opposite-side bulk slots free (k≥3). The bound is 6(2W+1)|X|m^(2k−4). Since |X|=O(m), every fixed vertex occurs in at most O_k(W m^(2k−3)) tuples, summing over its possible slots. Greedily select one tuple and discard all tuples sharing any of its at most 2k+1 vertices. This yields at least a_{c,C,k}Y^(1/3) tuples whose underlying vertex sets are mutually disjoint, because |X|m³/Y is bounded below by a positive multiple of Y^(1/3). Repetitions within a selected tuple are allowed.

Let h=2k+1. For each selected tuple take signed anchor values (b_i), (−c_i) and −x, divided by W. The absolute value of their total is <1. The sum of their floors is ≤0; the sum of their ceilings is ≥0. Choosing each signed coordinate independently to be its floor or ceiling achieves every integer between those two totals, hence achieves zero. Thus there are positive lags d_i with Σ_i σ_i d_i=0 and |anchor_i−d_iW|≤W. All anchors are at least eY/12≥4W, so rounding preserves their signs. Also d_max≤Y/W+1.

## Exact histogram bound for an odd cycle

For an ordinary shell histogram of length J write C_d=Σ_j n_j n_{j+d}, with zero extension. Pad with d_max zeros to a cyclic vector of length P=J+d_max. For d≤d_max cyclic and ordinary correlations agree exactly. Center that vector, u=n−q/P, and set E=Σu²=Q−q²/P. For one cyclic starting site use the cumulative signed lags to sample a closed list z₀,…,z_h=z₀ of values of u, allowing repeated sites. Since h is odd,

    2z₀ = (z₀+z₁)−(z₁+z₂)+⋯+(z_{h−1}+z₀).

Cauchy–Schwarz, then sum over all starting sites. Each edge contributes 2E+2(C_{d_i}−q²/P), since correlations are even on the cyclic group. Consequently

    Σ_i C_{d_i} ≥ h q²/P − hβ E,             β=1−2/h².          (2)

The optimal odd-cycle eigenvalue gives β=cos(π/h) instead, but (2) suffices. Put γ=1/(h²−2). If δ≤1+γ, then 1−βδ≥1/h². For λ=d_max/J, after dividing (2) by hq²/J its right-hand side equals

    (1+β)/(1+λ) − β(1+δ) ≥ 1−βδ−2λ.

Choose η=1/(16h²), take Y=ηM, and choose J₀ large enough that λ≤η+1/J≤1/(4h²) as well as W≤min(Y/3,eY/48). The latter follows from Y/W=ηJ. Thus every selected circuit has Σ_i C_{d_i}≥q²/(2hJ). Set W₀=16k.

## Summing the shell contributions

The anchor bound x≤Y<T puts each selected anchor strictly below all the shell endpoints. An endpoint pair in bins j and j+d_i gives x<b<c and |x+b−c|<2W. For each allowed lag, the number of ordered endpoint pairs is exactly C_{d_i}. The disjointness between selected tuples implies that a particular ordered triple (x,b,c) is counted at most h times, including repeated anchor slots in one tuple. Therefore each shell contributes at least a_{c,C,k}Y^(1/3)q²/(2h²J) distinct signed triples, at least a fixed positive multiple of W when q≥κM^(1/3). Distinct shells use disjoint endpoint pairs. Signed uniqueness for B₃ sets then puts all the triples from all shells into the same integer interval [−2W,2W], which has just 4W+1 entries. This gives the claimed constant bound.

## Arbitrarily located blocks and half-retained clouds

The same conclusion holds for every T≥0 with threshold δ≤1+γ/2, after increasing J₀. Take θ=(γ/100)². Trim the first r=ceil(θJ) bins, choosing J large so r≤2θJ. Cauchy–Schwarz gives removed mass at most √(rQ)≤q√(2θ(2+γ/2))≤3√θ q. With primes denoting the resulting histogram,

    q'≥(1−3γ/100)q,
    J'Q'/(q')²≤(2+γ/2)/(1−3γ/100)²≤2+γ.

The final inequality follows from (2+γ)(1−6γ/100)≥2+γ/2 for 0<γ≤1. The trimmed block retains critical size since M'≤M, and the terminally aligned subset still uses the original W. In the core proof replace η by θ/2: only an upper bound on η was required for (2), and the early-anchor construction holds at every sufficiently large Y=ηM'. The trimmed block begins at T+rW≥θM>ηM'. Increasing J₀ handles the corresponding constants. Disjointness is preserved.

In particular, in the spectral-flat cloud application of MesoscopicBins.md the surviving occupancy of a fixed fraction p of a flat cloud has δ≤p⁻¹−1+o(1) in the selected bins. With the same critical-size, common-width and disjoint-block hypotheses, p=1/2 gives δ≤1+o(1) and is covered by this arbitrary-location result. More generally any fixed survival fraction p>1/(2+γ/2) suffices. The constants depend on the critical prefix bounds; this argument does not force an arbitrary critical prefix to contain such clouds.

The argument works for a single finite B₃ prefix whenever the counts of the bulk annulus [eY,Y] and distinguished annulus [eY/12,Y/12] are each comparable to Y^(1/3) with common constants at every shell under consideration. The stated two-sided prefix growth guarantees precisely those counts. A lower bound at just one terminal point of a finite prefix need not supply the two annuli. Even a global positive lower cubic density has not been shown to force a family of critical-size shells with δ≤1+γ. This is a uniform variance obstruction and leaves the unrestricted liminf problem open.

## A finite Fourier proof with just one anchor annulus

The same qualitative improvement, with possibly different positive constants, holds for W≥1 and uses only a bulk anchor set B⊂A∩[eY,Y] with m=|B|≥bY^(1/3), b,e>0 fixed. The second distinguished annulus in the odd-cycle proof is unnecessary for this argument.

Write D=Y/W. Choose x uniformly in B and independently choose ξ=0 or 1 with equal probability. Let p be the law on integer lags d=floor(x/W)+ξ. Every chosen lag satisfies |x−dW|≤W; for eD≥2 every lag is positive. All lags are at most D+1. Use frequencies t∈[−1/2,1/2] and the unnormalized transform p̂(t)=Σ_d p(d)exp(2πitd). The independent rounding bit gives

    |p̂(t)|≤|cos(πt)|.

Let F=p*p*p. If a particular lag triple sums to s, the corresponding integer anchor sum lies within 3W of sW. There are at most 6W+1 integers in this interval and each has at most six ordered triple representations. Summing over the independent rounding choices costs at most probability one for each fixed anchor triple. Thus F(s)≤6(6W+1)/m³≤K/D for K=max(1,42/b³). Its support lies in the integers in [0,3(D+1)].

We claim that Re p̂(t)≥−ρ for all t with a uniform ρ<1, once D≥16K and eD≥2. Take τ=1/(1000K) and δ₁=τ. For |t|≤1/(8(D+1)), every phase in p̂ has nonnegative real part. For |t|≥τ, the rounding bit bounds the absolute value by cos(πτ). In the remaining band any circular phase arc of radius δ₁ (measured in turns) contains at most

    (3(D+1)|t|+2)(2δ₁/|t|+1)
      ≤38(D+1)δ₁+3(D+1)τ+2

integers s in [0,3(D+1)] through the map s↦ts modulo one. Indeed there are at most 3(D+1)|t|+2 component intervals before restriction to the integers, each of length at most 2δ₁/|t|. Multiplication by K/D bounds their F-mass by less than 1/2. Project F̂(t) onto its own phase; the complement of the arc contributes at most cos(2πδ₁) per unit mass. Since F̂=p̂³, it suffices to take

    ρ=max(cos(πτ), ((1+cos(2πδ₁))/2)^(1/3)) < 1.               (3)

Pad the shell histogram with ceil(D+1) zeros to an array on the cyclic group of P=J+ceil(D+1) sites. All lag correlations in p agree with their noncyclic values. Parseval and (3) at the P discrete Fourier frequencies give

    Σ_d p(d) C_d ≥ q²/P − ρ(Q−q²/P).

Let γ₁=(1−ρ)/(2ρ). For δ≤1+γ₁ the right side divided by q²/J is at least (1−ρ)/2−2(P−J)/J. Choose Y=ηM with η sufficiently small in terms of (1−ρ); then choose J large so D=ηJ meets the above thresholds and (P−J)/J≤(1−ρ)/8. This yields a positive lower bound (1−ρ)q²/(4J) for the average correlation, uniform in W.

When T>Y, the 2m anchor/lag choices provide exactly 2mΣ_d p(d)C_d ordered signed triples. Each actual triple appears once: x identifies the anchor, and its two possible lags are distinct and are determined by the endpoint bins. Signed packing again bounds all contributions from disjoint blocks by 4W+1. Trimming the initial bins as above, with γ₁ in place of γ and a smaller η if necessary, gives the arbitrary-location conclusion with threshold δ≤1+γ₁/2. This proof is finite, uses neither continuum smoothing nor compatible circuit extraction, and only needs the local critical-size anchor annulus for each considered shell.
