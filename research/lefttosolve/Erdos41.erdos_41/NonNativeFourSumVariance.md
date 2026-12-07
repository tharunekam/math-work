# Excess local variance at non-native four-sum lags

Let A be any ordinary integer B₃ set, finite or infinite. Write T=2^j, n=T^(1/3), F=A∩[0,T], Y=A∩(T,2T]. The finite common-hole theorem in [FiniteHereditaryCrossShellHoles.md](FiniteHereditaryCrossShellHoles.md) has a consequence for actual four-term integer correlations. It applies simultaneously to every retained past, every sufficiently large terminal subrow, every admissible smoothing, and almost every terminal *root* there.

Fix c,δ,κ>0, a root exception allowance γ>0, and a desired exceptional octave fraction ε>0. There is η>0 such that in every sufficiently long and sufficiently late interval of consecutive octaves, all but ε of the fraction have the following property. For every W⊆Y with |W|≥δ n and every c n²≤H≤ηT, all but fewer than γn sites y∈W have more than κH/n² other sites z∈W with 0<|z−y|≤H. At every one of those lags, **the true past four-term correlation vanishes identically**. All the positive lags among unordered pairs are distinct and are outside F−F. In particular these are discrepancies on new lags, even when all previously realized site differences are excluded. Explicit values for η and the window/scale cutoffs are supplied by the finite theorem with adjusted parameters below.

## A common Fourier prediction on every such lag

Choose any nonnegative real weights u,v supported on F with total masses U,V. Put

    r(d) = Σ_{a+b−a'−b'=d} u(a)v(b)u(a')v(b').

All r(d) vanish at the lags above. In fact if z−y=a+b−a'−b', cross addition gives equal three-term multisets with different terminal sites y,z; all other sites are old. For any even, nonnegative integrable frequency multiplier χ supported on |t|≤1/(6H) in the unit torus and at least 1/2 on |t|≤1/(12T), consider the low-frequency prediction

    g(d) = ∫ χ(t) |Σ_a u(a)e(at)|² |Σ_b v(b)e(bt)|² cos(2πdt) dt,

where e(t)=exp(2πit). For |d|≤H the cosine is at least 1/2 everywhere on the support. On the inner arc the real parts of the two sums are at least (√3/2)U and (√3/2)V; its length is 1/(6T). Hence

    g(d) ≥ 3 U²V²/(128T).

In a cyclic embedding of period M=8T the same argument holds for any adaptive subset of frequencies of absolute representative at most M/(6H) containing zero. The normalized Fourier sum has nonnegative real parts on the lags and its constant mode alone gives U²V²/M. Use a symmetric subset for a real-valued prediction. These conclusions include a singleton zero-frequency predictor and the usual low-pass sums but do not require probability or phase independence.

Let Λ contain the positive lags ≤H outside F−F. For any threshold K>0 the finite theorem can force more than K H/n *common* zero lags from W in Λ. Therefore, writing b=3U²V²/(128T) in the continuous case,

    Σ_{d∈Λ} |r(d)−g(d)|² > K (H/n) b²

when U,V>0, and with a non-strict inequality for vanishing weights. The same estimate with factor K/2 holds after discarding any KH/(2n) lags. The same actual zero lags work for all the weights and predictors. If U,V≥ρ n for some fixed ρ>0, this is at least a constant times Kρ⁸ Hn. Thus for a candidate with a positive lower cubic count, the local squared deviation per available lag must exceed every fixed multiple of T^(1/3), on the rich octaves given by the theorem. The reference Hn is the scale of H independent counts each having variance of order n; no stochastic model is used to bound the actual counts. The conclusion concerns the sum over lags; it does not assert a pointwise lower variance at every short lag.

For a good root y the sum over its directed neighboring lags alone exceeds κ(H/n²)b². With retained masses ≥ρn this is at least a constant times κρ⁸H. This assertion allows the old weights to be selected separately for every root and terminal subrow.

## Passing from total holes to individual roots

Triple counting gives |Y|≤4n. Apply the finite theorem with retained mass threshold min(δ,γ,1) and gap-count parameter max(K,2κ+1). If at least γn roots of W have at most κH/n² neighbors, retain these roots as V₀. The number of unordered V₀-pairs at distance ≤H is at most |V₀|κH/(2n²)≤2κH/n. Their differences are distinct by B₂. This contradicts the theorem on the hereditary subrow V₀, proving the root assertion. Applying it directly to W gives the total variance bound. As in the cited result, the finite parameters may be very large; K is fixed before choosing η and the minimum octave.

If |A∩[1,T]|≥d n eventually, then rich terminal octaves occur with a positive lower frequency depending only on d. Indeed the uniform cubic upper bound and the lower bound at 2^mT give at least (d/2)(2^mT)^(1/3) new sites in some fixed number m of consecutive octaves. If all their counts were less than δ_d times their individual cubic scales, a geometric-series upper bound would contradict that gain for sufficiently small fixed δ_d. This gives the positive frequency assertion after making the exceptional fraction ε smaller. Neither the lower-density hypothesis nor a Fourier hypothesis is used in the finite hereditary theorem.

The checker [check_non_native_four_sum_variance.js](check_non_native_four_sum_variance.js) evaluated every ordered four-term lag for two ordinary cubic Bose rows using 24 choices of cutoff, terminal window and past thinning. All 1028 counted common-hole incidences were non-native lags; the exact rational constant-mode squared-error lower bound passed in each case. This gives an unconditional obstruction for a possible infinite row. No uniform upper variance estimate eliminating it is known from this argument.
