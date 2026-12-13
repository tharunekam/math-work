# Exponential maximal common-suffix bound (generation 79)

This is an independent algebraic audit and strengthening of the finite martingale argument in generation 78 (`39d32849b2907959fc49c159a1b4abc8948aa62c`), using its notation and inherited absolute bucket estimates. It is not an assertion of simultaneous primality or a full-target result.

## Finite lemma

For K weighted inventories and suffix primes q, write A for current normalized surviving competitor mass and A_b for its bucket at digit b. At each step choose a common uniform digit outside H_q, with r=|H_q|<=K<=q/2, and assume A_b<=b_q deterministically on every path. Let L=sum_q b_q/q, q_0=min q (empty suffix is trivial). Suppose A_0<=2 eta^2 for each inventory, 0<eta<=1/8, and 4 K L<=eta^2. Then the fraction of allowed common suffix vectors at which **some** inventory exceeds eta at **some** stage is at most

    K exp(-min{eta/(128 L), q_0/16}).

If L=0 there is no failure. This improves g78's 96 K L bound in the asymptotic range of its application; one may take the minimum of the two bounds.

## Proof

The update is A'=q/(q-1)(A-A_b). Direct averaging gives d=E[A'|past]-A=(q A_H-r A)/((q-1)(q-r)), where A_H=sum_{b in H_q} A_b. Thus d<=4 K b_q/q, and Var(A'|past)<=8 b_q A/q: the latter follows from E[A_b^2|past]<=b_q A/(q-r) and q/(q-1)<=2. This independently reproduces the g78 formulas, including duplicate forbidden digits and zero mass.

For a single inventory stop at its first mass A_j>eta, retaining the crossing increment; if no crossing, stop at the last step. Put M_j=sum of centered increments up to this stop. Before the stop A<=eta, and the centered increment Y=q/(q-1)(E[A_b|past]-A_b) satisfies the **one-sided** bound Y<=4 eta/q<=B=4 eta/q_0, even when its negative part is larger. Its conditional second moment is at most v_q=8 eta b_q/q. After stopping Y=0 and both inequalities remain true. The deterministic variance budget is V=sum v_q=8 eta L. If crossing occurs, telescoping and the upper drift sum give M_last>eta-A_0-4KL>=eta-3eta^2>=eta/2=t. This uses the crossing increment, not the next step.

For every real x<=1, e^x<=1+x+x^2: for x<=0 use the Taylor integral remainder bound e^u<=1 on [x,0]; for 0<=x<=1 use the exponential power series and sum_{k>=2}1/k!<1. Hence for 0<lambda<=1/B,
E[e^(lambda Y)|past]<=1+lambda^2 v_q<=e^(lambda^2 v_q).
Iterated conditioning gives E[e^(lambda M_last)]<=exp(lambda^2 V). Markov gives P(cross)<=exp(-lambda t+lambda^2 V). If V=0 the centered increments vanish almost surely and the drift guard precludes crossing. Otherwise lambda=min(t/(2V),1/B) yields exp(-min(t^2/(4V),t/(2B)))=exp(-min(eta/(128L),q_0/16)). Apply the union bound without assuming independence between inventories. Uniform allowed digit vectors give the same fraction as probability. This proof does not use a two-sided bound on increments and does not appeal to an unproved prime-distribution statement.

## Application and limits

In g78's application L<=C S(log B*)^(3/2) B*^(-1/4) and q_0>B*, eta=exp(-c5 V_parameter^2/S). Thus under its inherited analytical estimates one may use K up to floor(c eta^2 B*^(1/4)/(S(log B*)^(3/2))) for a sufficiently small absolute c, subject to the already stated availability of early classes and all prior parameter hypotheses. This family size is B*^(1/4-o(1)) as the parameter grows. The larger admissible range already follows from g78's exact finite drift guard; the new contribution is the exponential failure bound, which in that range is at most K exp(-c' eta B*^(1/4)/(S(log B*)^(3/2))). This is much smaller than the polynomial tail. Each early class retains its own protected value and own progression. No claim of simultaneous distinct prime values, unrestricted Catalan rows, or universal positivity follows.

The finite lemma has been checked by an exact rational regression (run `node exponential_suffix_verify.mjs`), enumerating jointly allowed digit trees with actual Fibonacci-Catalan weighted shifts, including deliberately unguarded stress inputs to exercise stopping. The stress cases are NOT instances of the theorem. The checks include exact conditional mean/variance, one-sided increment, rational polynomial mgf upper bound, stopped telescoping, and terminal martingale centering. They check the finite algebra rather than the analytic inputs or the real exponential inequality. The proof above is a written independent derivation of the finite lemma; the inherited asymptotic bucket and prime estimates still require independent analytical review, and no Lean formalization of the new lemma is claimed.

Preserve prior authorship and references in g78/g77/g75. No upstream submission is intended for this partial result.
