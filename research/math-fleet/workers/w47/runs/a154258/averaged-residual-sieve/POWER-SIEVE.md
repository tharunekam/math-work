# Average number of survivors at a power sieve threshold

Let R(n) be the number of distinct odd prime residuals n−h≥3, where h ranges over the eligible shifts S. For 0<θ<1 let Vθ(n) count residuals r≥3 that are odd and have no proper divisor d with 1<d<nᶿ. Define B=4/(9(log φ)²) as in the [shift count](../consecutive-shifts/prefix-maximum/PROOF.md). For fixed u=1/θ>1 and Buchstab's function ω,

    Σ_{n≤X} R(n) ∼ B X log X,
    Σ_{n≤X} Vθ(n) ∼ B uω(u) X log X.

Consequently the fraction of all surviving incidences (n,r) for which r is prime tends to 1/(uω(u)). The corresponding prime and survivor leading coefficients on either input parity are each half of those displayed. This is an incidence-weighted prime fraction; a pointwise lower bound on R(n) requires information about how incidences are distributed over inputs.

## Proof

Write A(X)=#(S∩[0,X]). Every pair (h,r) determines its input uniquely. For primes an upper bound is A(X)π(X). For fixed 0<η<1, the pairs h≤ηX, 3≤r≤(1−η)X give a lower bound A(ηX)(π((1−η)X)−1). The prime number theorem and A(ηX)∼A(X)∼B(log X)² give the first assertion on letting η decrease to zero.

For the sieve count, write Φ(x,y) for the number of integers through x with no prime divisor ≤y. The classical Buchstab estimate gives Φ(x,y)∼xω(log x/log y)/log y for log x/log y tending to a fixed number >1. In particular, for every fixed b∈(0,1] and y=Xᶿ its value at x=bX is asymptotic to b uω(u)X/log X. Buchstab's function is continuous above 1 and satisfies ω(u)=1/u for 1≤u≤2 and (uω(u))′=ω(u−1) for u>2.

For a lower bound pair h≤ηX with 3≤r≤(1−η)X having no prime factor ≤Xᶿ. For large X these r are odd; removing the integer 1 changes the product count by at most A(X). Each such r survives at n=h+r. Divide the resulting bound by B X log X and let η decrease to zero.

For an upper bound first remove r≤X^(1−ε). There are at most X^(1−ε)A(X)=o(X log X) such incidences. All remaining composite survivors have least prime factor ≥nᶿ≥rᶿ>X^(θ(1−ε)). The surviving primes omitted by the same roughness cutoff contribute at most π(X^(θ(1−ε)))A(X)=o(X log X). The remainder is bounded by A(X)Φ(X,X^(θ(1−ε))). Now let ε decrease to zero and use continuity of uω(u). Fixed cutoff factors or integer rounding are absorbed by the same strict-exponent squeeze. Input parity follows by choosing the opposite shift parity because r is odd.

## Elementary verification in the semiprime range

For 1/3≤θ<1/2 at most two prime factors, counted with multiplicity, can occur in a composite survivor. Indeed three such factors would force r≥n^(3θ)≥n. Here uω(u)=1+log(u−1), so the composite-to-prime incidence ratio tends to log((1−θ)/θ). The prime fraction ranges from 1/(1+log 2) at θ=1/3 up to 1 in the limit θ→1/2.

This coefficient has an independent derivation. Count p≤q with pq≤X, Xᶿ≤p≤√X. The elementary prime number theorem uniformly gives π(X/p)∼ X/(p log(X/p)) on this range since X/p≥√X. Removing q<p and handling p=q costs O(π(√X)²)=O(X/(log X)²). Partial summation in p now gives the leading coefficient of X/log X as

    ∫ from θ to 1/2 dt/(t(1−t)) = log((1−θ)/θ).

Changing the p restriction to p≥(pq)ᶿ adds at most π(Xᶿ)π(X^(1−θ))=O(X/(log X)²) pairs, since p<Xᶿ implies q≤p^((1−θ)/θ)≤X^(1−θ). These give an upper bound before multiplication by A(X). For a lower bound use p≥Xᶿ, pq≤(1−η)X, and h≤ηX. The same partial-summation estimate for pq≤(1−η)X acquires the factor 1−η. Let η decrease to zero. This proof uses only the prime number theorem and the shift count.

At θ=1/2 the **real** cutoff excludes every composite, because r<n. At c√n for fixed c<1 the composite count has a smaller, explicitly computed order X; see [the boundary calculation](SQUARE-ROOT.md). Neither averaged result resolves every input in Sun's conjecture.

For the classical rough-number input see Kai Fan, *Numerically explicit estimates for the distribution of rough numbers*, Journal of Number Theory 260 (2024), 120–150, equations (1.1)–(1.2) and the discussion of Buchstab's estimate. [Open paper](https://arxiv.org/abs/2306.03347)
