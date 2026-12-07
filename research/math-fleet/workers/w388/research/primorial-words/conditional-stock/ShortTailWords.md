# Exact labelled gap multiplicities when the new primes have comparable size

Fix a compatible CRT phase for all primes at most L and preserve k protected offsets in a length-L window. Let n other offsets survive that phase. The full stock is admissible and therefore k+n=O(L/log L) by the standard admissible-tuple bound cited in ConditionalStock.md. Set d_p=p−k. Suppose x/L→b with 1<b<∞, and let r be the number of primes in (L,x]. Prescribe one *particular* final subset of s of the n labels, with m=n−s required deaths. All CRT probabilities below condition on preserving the original k labels. In this regime one-site survival A=∏(1−1/d_p) approaches one, so a fixed-density asymptotic cannot simply be substituted.

## A finite count from first-hit rows

Every history giving this word assigns each of the m missing labels to the row that kills it, an injection into the r distinct prime rows. A given injection has probability

    ∏_{p assigned} 1/d_p · ∏_{p unassigned} (1−j_p/d_p),

where j_p is the number of the n labels still alive just before p. This counts all allowed assignments of a row, including selecting the class of a site that died earlier. On an assigned row the killing class is forced because all offsets differ modulo p. If m>r the word is impossible. For m≤r summing gives

    ∏_p(1−n/d_p) · m! e_m((1/d_p)_p) ≤ P(word) ≤ m! e_m((1/d_p)_p).

Here e_m is the elementary symmetric polynomial, with e_0=1. Since n/d_p=O(1/log L) uniformly and Σ1/d_p∼log(b)/log L, the lower multiplier is exp(−O_b(n/log L)). The independently thinned probability is A^s(1−A)^m. If w_p=(1/d_p)/(Σ_q 1/d_q), comparison yields

    log(P(word)/(A^s(1−A)^m)) = log(m! e_m(w)) + O_b(n/log L).

The term m!e_m(w) is exactly the no-collision probability of m independent draws from the r prime rows with weights w. The elementary estimate 1−A=(Σ1/d_p)(1+O_b(1/log L)) justifies the denominator uniformly. These finite inequalities make no independence assumption about the genuine labelled survivors.

## Rate at the natural size of an admissible old stock

Write κ=m/r and let ā=log(b)/(b−1). For sequences with m≤r and m/r→κ₀∈[0,1], the actual-to-iid log probability divided by r converges to

    κ₀ log κ₀ − κ₀ − κ₀ log ā
    + inf_{z>0} [ (1/(b−1))∫₁ᵇ log(1+z/t) dt − κ₀ log z ].

Use 0 log 0=0 and the endpoint infimum at z↓0 or z↑∞. For 0<κ₀<1 its unique minimizing z satisfies

    z log((b+z)/(1+z)) = (b−1)κ₀.

To verify the coefficient estimate, put a_p=L/d_p. Their empirical law converges to 1/t for t uniform on [1,b] by the prime number theorem, and they stay between positive fixed bounds. Choose z_L with Σ z_L a_p/(1+z_L a_p)=m. It converges to the displayed z. For independent Bernoulli parameters z_L a_p/(1+z_L a_p) and sum S,

    e_m(a)=∏(1+z_L a_p) z_L^(−m) Pr(S=m).

A Chebyshev interval of O(√r) around the mean contains a mass at least c/√r at some integer. On this interval consecutive coefficient ratios are bounded above and below by constants depending only on κ₀,b: multiply each j-subset by all remaining weights and divide by j+1. Thus log Pr(S=m)=o(r). Stirling's formula applied to m!e_m(a)/(Σa)^m gives the claimed limit. For κ₀=1 write e_m(a)=(∏a)e_{r−m}(1/a); compact positive bounds and r−m=o(r) yield log e_{r−m}(1/a)=o(r). For κ₀=0, the collision logarithm is between −O_b(m²/r) and zero when m=o(r), by drawing successively with bounded normalized weights; the formula equals zero. The condition m≤r matters at the endpoint, as m=r+1 already has zero true probability.

## Relative correction at the smaller birthday scale

If n=O(√(L/log L)), then uniformly in the specified m missing labels the probability ratio equals

    P(word)/(A^s(1−A)^m)
      = exp(−m² (1−1/b) log L/(2 L (log b)²) + o(1)).

To keep a relative error o(1) here, condition the independent thinning model on this exact specified final subset. The m death times are independent with probabilities h_p=A_{<p}/(d_p(1−A)), where A_{<p} is the one-site survival product before row p. Histories with tied deaths have zero true probability. On any no-tie history the log likelihood ratio of genuine to independent dynamics equals the exact sum in LabelledLifetimes.md. Its absolute value is O_b(n²Σ d_p⁻²+n²/(L−k))=o(1): each non-death contributes O(j_p²/d_p²), each of at most n death rows O(n/d_p). Therefore the final-subset ratio is (1+o(1)) times the probability that these m independent conditional death times are distinct.

Uniformly A_{<p}=1+O_b(1/log L), and by the prime number theorem Σh_p²∼(1−1/b)log L/(L(log b)²), with max h_p=O_b(log L/L). For independent draws, pairs of coincident times have mean binom(m,2)Σh_p²=O(1). Their count is asymptotically Poisson in the sense that the no-pair probability is exp(−binom(m,2)Σh_p²)+o(1). For completeness, in each fixed factorial moment the disjoint pair graphs give the corresponding mean power up to o(1). A graph of intersecting pairs with v vertices and c connected components contributes at most O((m²Σh_p²)^c(m max h_p)^(v−2c)); some component has at least three vertices, so that is o(1). Truncated inclusion–exclusion and bounded limiting means finish the claim, including vanishing mean. As the mean stays bounded, the absolute o(1) is also relative. This birthday correction concerns conditional frequencies of actual residue assignments. It provides no worst-case upper bound for Y.

The finite replay traverses 19,824 labelled first-hit assignments across 504 small row systems. All 3,528 exact integer comparisons passed, including first-hit reconstruction, both coefficient bounds, the product relaxation and exact support. Both bounds are strict in 180 of the systems. This checks the finite identities only.

## Short prime intervals without a short-interval prime number theorem

Suppose instead x−L=o(L), and use the observed prime count r in (L,x]. Every d_p=L−k+O(x−L+1). Put ρ=(x−L+1)/(L−k) and assume r≥1. The normalized weights (1/d_p)/Σ1/d_q all lie in [(1−O(ρ))/r,(1+O(ρ))/r]. Comparing products of m distinct weights term by term, and using the finite injection sandwich, gives uniformly for m≤r

    log(P(word)/(A^s(1−A)^m))
       = log((r)_m/r^m) + O(mρ + n r/(L−k)).

Here (r)_m=r!/(r−m)!, with (r)_0=1. This bound takes the old stock size and the actual future primes as inputs. If r→∞ and m/r→κ∈[0,1], its error is o(r), giving the universal rate −κ−(1−κ)log(1−κ). For fixed positive r the multiplicative correction tends to (r)_m/r^m uniformly in m≤r. No new asymptotic is needed for the number of primes in the shrinking relative interval.

For the finer scale n=O(√r) and r→∞, use the no-tie likelihood argument above rather than the termwise O(mρ) error. Every normalized conditional death-time probability is (1+o(1))/r since A_{<p}=1+O(r/(L−k)). The entire no-tie history log error is O(n² r/(L−k)²+n²/(L−k))=o(1), as r≤x−L+1=o(L). The birthday ratio is therefore exp(−m²/(2r)+o(1)). This also allows irregular local distributions of primes. For m>r the exact probability remains zero.
