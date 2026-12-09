# The Shannon information transition for random primorial words

Let the integers in a fixed interval of H sites survive exactly when they avoid one independently uniform residue A_p at every prime p≤X. Write D for the labelled set of surviving sites. Equivalently D is the observed binary word from a uniform CRT shift. The total input entropy is θ(X)=∑_{p≤X}log p∼X. Natural logs and Shannon entropy are used throughout. Put L=log H, J=log L and B₀=HJ/L².

**Theorem.** For X∼c B₀ with 0<c<∞, define κ=e^(−γ)/c. Then

    Ent(D)/X → ∫₀¹ min(1,κ/t) dt
             = 1                         if κ≥1,
             = κ(1+log(1/κ))             if 0<κ<1.

Moreover Ent(D)/θ(X)→1 if X→∞ and X/B₀→0, and Ent(D)/X→0 if X/B₀→∞. Thus the cutoff changes from carrying essentially the full information in the prime phases to carrying a vanishing fraction on the scale H loglog H/(log H)². The earlier polynomial-scale theorem [PRIMORIAL-ENTROPY.md](PRIMORIAL-ENTROPY.md) determines a different normalization. At the present scale its order-H/log H coefficient is zero on both sides and does not resolve the transition.

## Upper bound from the old survivor set

Set V(y)=∏_{p≤y}(1−1/p) and h(v)=−v log v−(1−v)log(1−v), by continuity at the endpoints. For every y≤X,

    Ent(D) ≤ θ(y)+HV(y) h(1−V(X)/V(y)).

Indeed reveal the entire old phase, then record the death indicator of every old survivor. Conditional on the old phase their marginal death probabilities are all δ=1−V(X)/V(y); their joint entropy is at most the sum of the binary entropies. The mean number of old survivors is exactly HV(y). For b∈(0,1) fixed take y=bX. The prime number theorem and partial summation give δ∼log(1/b)/L, and hence h(δ)∼log(1/b)J/L. Mertens' product theorem gives V(y)∼e^(−γ)/L. Consequently the upper limit of the ratio is at most b+κ log(1/b), also valid at b=1 by the input entropy. Its minimum over 0<b≤1 is the stated answer.

If f=X/B₀→∞, first suppose X≤H² and take y=X/√f. Then log y is comparable to L and δ≪(1+log f)/L by summing reciprocal primes in geometric bands. Using h(δ)≤δ log(e/δ), or h(δ)≤log 2 when this is stronger, gives an upper ratio O(f^(−1/2)+(1+log f)/f). When X>H² the H binary observations have entropy at most H log 2, which suffices.

## Concentration of a true residue class

We give the short second-moment calculation to specify precisely which random phases are averaged. On a quotient interval of h integers, let T be the number surviving independently uniform rows at the primes dividing any squarefree Q. Write V=φ(Q)/Q. Then E T=hV and Var T≤hV. This is the classical reduced-residue variance bound, as in [Hausman–Shapiro and Montgomery–Vaughan](https://doi.org/10.1007/s00209-024-03601-w).

For sites differing by m, the joint survival probability equals ∑_{d|Q}c_d 1_{d|m}, with c_d=∏_{p|d}(1/p) ∏_{p|Q,p∤d}(1−2/p)≥0. Thus ∑c_d=V and ∑c_d/d=V², including p=2. The number of ordered pairs of sites equal mod d is h²/d+d{h/d}(1−{h/d}); its excess over h²/d is at most h. Sum with weights c_d. The calculation includes coinciding sites and all interval origins.

Give the observer the early phase through y=H/L³. Its entropy θ(y)=o(X). Later we remove the need for this side information. Fix α>0 and p∈[αX,X]. Before the rows above y act, the class A_p contains a number T_p of surviving sites. Conditional just on the chosen class A_p, the quotient progression has h=floor(H/p) or ceil(H/p) sites. Multiplication by p permutes the residues at every old prime, so the preceding variance bound applies without any change. Set μ_p=(H/p)V(y). With r_H=(J/L)^(1/4) and k_p=floor((1−r_H)μ_p), it follows uniformly on the prime band that

    μ_p ∼ (κ/(p/X)) L/J,     Pr(T_p<k_p)=o(1).

The possible one-site rounding in h changes its mean by at most V(y). Here r_H² μ_p tends to infinity. These probabilities average over the early phase and A_p.

## Bounding the list of competing classes

For each p in the band, the observer constructs the list of all residues a having at least k_p sites in the labelled old stock and no sites in the final word D. Its true class is on the list except with the preceding probability. To estimate false entries, now condition on the full early phase and on A_p, which leaves all other late rows independent. For a false class, q>y, q≠p can hit at most one of its old sites because their quotient indices range over fewer than y consecutive sites. For any fixed j sites there, the probability they all die is at most δ^j, where δ=1−V(X)/V(y) bounds the actual single-site death probability when p is omitted.

For completeness, write C_j for the chance that j specified labels are all dead. On exposing a fresh row q, C'_j=(1−j/q)C_j+(j/q)C_(j−1). This follows from the mutually distinct residues of those labels, independently at every row. The inequalities C_j≤a^j are preserved with a'=a+(1−a)/q, by the binomial theorem. Start with a=0. Nothing in this argument conditions on the terminal word or on a false class passing its test.

Consequently the expected list length is at most 1+pδ^(k_p). Let ξ_p be the probability that the true class is missing. Given D and the early phase, first encode its membership bit. On failure the class index costs at most log p, and on success it lies in the displayed list. Jensen's inequality bounds its conditional uncertainty by

    h(ξ_p)+ξ_p log p+log(2+pδ^(k_p)).

Here δ≪J/L, so log(1/δ)≥(1−o(1))J; only this one-sided bound is needed. Uniformly on the band the reduction from its pre-observation entropy is therefore at least

    min(log p, k_p·(1−o(1))J) − o(log p)
      = (min(1, κ/(p/X))−o(1)) log p.

The early phase can supply at most o(X) total information. Conditional subadditivity over the remaining prime rows, followed by the prime number theorem and α↓0, proves the lower integral and the theorem. In fact, for any closed subinterval of 0<p/X<min(1,κ), the true class is present with probability 1−o(1) and the expected number of false entries tends to zero. This recovers an individual residue at every such prime with vanishing error probability, uniformly on that subinterval.

For X/B₀→0, the earlier [phase-decoding theorem](PHASE-DECODING.md) gives the result for X≤H/L³. On subsequences with H/L³<X=o(B₀), first use that theorem up to H/L^(5/2); the remaining case X>H/L^(5/2) ensures y=o(X). The same list proof then has μ_p≫L/J and can use k_p=ceil(2L/J) throughout every fixed upper prime band. Its list error tends to zero uniformly. This proves the full subcritical ratio.

## Which primes supply the information?

The observer can recover all early rows through H/L³ directly from the final word with probability 1−exp(−L^(1+c')) for some c'>0 on the critical scale. For each early p every allowed quotient progression has length ≥L³−1. Apply the single-interval void bound from PHASE-DECODING.md at cutoff X to the quotient with the p row adjoined independently. Taking any fixed d∈(1/3,1/2) makes both h^d/log h and h/log(2X) exceed L^(1+c') after reducing c'. A union bound over the early residues proves the assertion. Thus the conditional entropy of the entire early phase given D is o(1) in absolute units. Supplying it in the individual list decoder changes any row's conditional uncertainty by at most o(1).

For every family U of primes through X, potentially depending on H but fixed before observing the word, the same proof gives the uniform refinement

    I((A_p)_{p∈U}; D)
       = ∑_{p∈U} min(1, κX/p) log p + o(X).

Indeed independent inputs imply ∑ I(A_p;D) ≤ I((A_p)_p;D)=Ent(D). The preceding uniform lower bound for each row, up to total losses o(X) by first cutting off p<αX, and the matching global upper integral imply that the sum of the absolute discrepancies from the displayed individual targets is o(X). The conditional total correlation ∑ Ent(A_p|D)−Ent((A_p)_p|D) is then o(X). For any subset its corresponding conditional total correlation lies between zero and the global value, giving the uniform joint conclusion. This describes information in the labelled word; full simultaneous uniqueness of all phases at criticality is a separate question.

## Reproduction and attribution

The W383 reviewer independently checked the change from unconditional concentration to the conditional false-list estimate and the matching variational expressions. The finite program [check-transition.cjs](check-transition.cjs) scans complete wheels, observes the binary word from every CRT phase and computes exact conditional-frequency tables for each late prime. It tests the false-list probability estimate, the finite list-entropy inequality, and the lower and upper bounds on true word entropy. Output is [transition-replay.json](transition-replay.json). The finite enumerations use floating-point logarithms with a 10^(-10) check tolerance. The asymptotic statement is a paper result.
