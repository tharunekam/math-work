# A continuous region for the largest two primes

## Status of the exceptional-set input

The unconditional numerical bound below is withdrawn pending a replacement estimate. Gafni and Tao identify a gap in Bazzanella's argument for 1/6 < θ ≤ 1/2 in the discussion of Lemma 1.1 and in Section 3 of *On the number of exceptional intervals to the prime number theorem in short intervals*. The determinant of the conclusion here is the exceptional-set exponent, and the rectangles or wedge below use that disputed range. The deterministic transfer, rational integrations and numerical receipts describe a conditional implication. They do not certify the missing prime estimate. [Published correction and replacement theorems](https://arxiv.org/abs/2505.24017).

Assume the Euler-log distribution has a finite, strictly positive ordinary derivative at an interior ordinate. Use the conditional signed prefix windows and logarithmic prime exponents of mixed-prime-ladder.md. Write α=30/43, κ=40/59 and b=1/2. At the two largest selected exponents v and u, the full open region

    6/11 < v < α,      max(4/5−11v/20, αv) < u < 1/2

has exact limiting conditional density dv du/v. Its total mass belongs to [0.006948221295747, 0.006948221295748]. A lower configuration may still be tested as in sub-square-root-pair-kernel.md. This continuum and the disjoint transitions below give a normalized conditional entropy liminf of at least 0.329727228755499. At a nonattained rational center they give a normalized conditional mean log reduced denominator of at least 1.329727228755499. Both are necessary conditions for the hypothetical derivative. Its existence or impossibility remains open.

## Uniformity up to the lower envelope

In the separated inverse-window lemma from sub-square-root-pair-kernel.md the inequalities are u>αv and 2u>1−v(1−μ), with θ<2−1/v. In the first range of Bazzanella's exceptional-set bound, μ=(11−6θ)/10 for 1/6<θ≤121/273. For 6/11<v<273/425 take θ just below 2−1/v. The second lower threshold for u tends to 4/5−11v/20. The crossing with αv is v₀=688/1073, strictly before 273/425. For larger v freeze θ at 121/273, decreasing it slightly at equality if necessary. The exceptional-set threshold now decreases with v and the preceding-prime threshold αv increases. At v=273/425 the latter already exceeds the former. Since α²<1/2, the wedge stays nonempty up to α. Every compact subset is covered by finitely many rectangles with strict margins, for each of which the deterministic inverse kernel applies. Exhaust by such boxes. The claim on the open region is for the limiting measure tested on its continuity sets; for the entropy bound exhaustion from inside suffices. Source for the short-interval estimate: D. Bazzanella, Primes in almost all short intervals II, Lemma 1, https://iris.polito.it/handle/11583/2984169 .

## Disjoint low-density single transitions

For κ<v<α the older BHP minorant of density γ=9/100 can still be used. Impose the stricter second-prime condition u≤αv. All exact pairs in the new wedge have u>αv; all the old exact pairs and Jia pairs have u>1/2. Thus there is no shared positive mass between the retained branches. The coarse process under this BHP transition is tested with maximum ≤α. Its unnormalized conditional probability tends to α because the complementary maximum in (α,1) has density one. This boundary is also obtained by restricting the exact pairs to u>(α+η)v and the BHP branch to u≤(α+η)v, and then taking η down to zero. The exact single law on (α,1) makes the cost of the cutoff shrink to zero. Conditional lower statistics use the fixed-depth nonnegative approximations from mixed-top-rank-lower-law.md. The ratios across actual prime deletions satisfy v>1/2 and u/v>1/2, as required for the rational-denominator argument.

## Fixed-point calculation

With maximum cutoff T≥α, only the exact upper single term depends on T. At the fixed point, F(α)=(1+α²)F(1)/2−α(1−α). The resulting BHP integrand is γ α((1+α)v−1) in the constant term and γ v(1+α²)/2 multiplying F(1). The term before substitution is γ[(2v−1)α+vF(α)] integrated from κ to α. The two remaining upper-pair integrals have v from 15/28 to α with weight 1 and v from 20/39 to 15/28 with Jia weight 1/200, in both cases 1/2<u<v.

Over a piece L(v)=A+Bv of the new lower boundary, integrate (b−L)/v for the probability, (b−L)+(b²−b+L−L²)/v for the immediate entropy reward, and (b²−L²)/(2v) for the restart coefficient. The pieces meet at v₀. Including all branches, the constant and restart coefficient belong respectively to [0.238126979117962,0.238126979117963] and [0.277806142923854,0.277806142923855]. Before fixed-point substitution the positive coefficient operator has norm less than 0.279027: the exact transitions depend only on F(1) and the BHP coefficient is γ times the integral of v. This justifies finite-depth iteration followed by the limit. Divide the constant by one minus the restart coefficient. The enclosed values were obtained from rational arithmetic and rational upper/lower series for each logarithm.

Run `node arithmetic/continuous-pair-kernel.js` from this directory. The earlier rectangular checker exposes the same rational-arithmetic routines and its command still gives the preceding independent constant.
