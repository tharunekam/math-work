# Shannon entropy and the best polynomial observation cutoffs

Let X_z be the labelled set of survivors in H consecutive sites when the forbidden rows through z are independent and uniform. Equivalently it is the binary word seen at a uniformly chosen beginning in the full primorial period. All information quantities use natural logs. Put B_H=H/log H and h(t)=−t log t−(1−t)log(1−t).

For H→∞ and log z/log H→A∈[0,∞], the limit of Ent(X_z)/B_H is e^(−γ)h(1/A) if 1<A<∞, and zero otherwise. Its largest possible value is e^(−γ)log 2 and is achieved at z=H^{2+o(1)}. Here γ is Euler's constant. In the interior range the normalized information of the actual sampled word, −log μ_z(X_z)/B_H, tends in probability to this same constant. Thus for every fixed ε>0, words of individual probabilities between exp(−(c+ε)B_H) and exp(−(c−ε)B_H) have total probability tending to one, with c=e^(−γ)h(1/A).

## The labelled initial state

Set u=H/log²H. The actual labelled stock U through u has entropy at most log P(u)=θ(u)=o(B_H), since an entire low-prime phase determines it. The upper sieve gives |U|≪B_H for every low phase (use the rows through sqrt H). For u<z≤H^{1+o(1)} with log z/log H→1, the probability that any fixed site of U is removed by the independent intervening rows is δ=1−∏_{u<p≤z}(1−1/p)=o(1). Conditional on U the entropy of all the death indicators is at most |U|h(δ), by subadditivity. If z≤u, the whole entropy is ≤θ(u). In particular the labelled stock S=X_H satisfies Ent(S)=o(B_H). For A<1 we eventually have z≤u.

Write T=|S|. Linearity gives E T=H φ(P(H))/P(H)=(e^(−γ)+o(1))B_H by Mertens. The unconditional Montgomery–Vaughan reduced-residue second-moment upper bound is Var(T)≤H φ(P(H))/P(H), so T/B_H→e^(−γ) in probability. This uses the random translate of a genuine full interval.

## Entropy of the later rows

In the interior range θ=∏_{H<p≤z}(1−1/p)→1/A. Conditional on the entire S, the independent comparison law Q gives each of its T sites one Bernoulli(θ) survival. The true law P has exactly these one-site marginals. Therefore

    Ent(P) = T h(θ) − D(P ‖ Q).

The uniform first-death likelihood bound in SHARP-PHASE-MASS.md gives |log(P(x)/Q(x))|=O_A(T²/H) for every labelled subset. In particular the divergence D is bounded by O_A(T²/H)=o(B_H). The entropy of the observed set is between E[Ent(P)] and that quantity plus Ent(S). These facts prove the interior formula. If A=∞, θ→0 and the marginal subadditivity bound Ent(P)≤T h(θ) suffices. Compactness of the exponent interval [0,∞] shows that the single-cutoff supremum has the stated asymptotic and every asymptotically maximizing sequence has exponent approaching 2.

For equipartition, conditional on S the true survivor count V has variance at most T: two different old sites have joint survival ∏(1−2/p)≤θ². Consequently V−Tθ=o_p(B_H). The log likelihood estimate makes −log P(X_z|S) equal to T h(θ)+o_p(B_H). When removing the conditioning use both directions. Pointwise μ_z(X_z)≥P(S)P(X_z|S), and −log P(S)=o_p(B_H) by Ent(S)=o(B_H) and Markov. Conversely E[μ_z(X_z)/P(X_z|S)]≤1, because for each S the sum over possible X_z is at most one. This bounds the probability of a discrepancy in the other direction exponentially. At A≤1 and A=∞ the zero information limit in probability follows already from the upper entropy bound.

At the balanced cutoff z=H^{2+o(1)}, let K=ρ*(H) as in the companion paper. For every fixed order 0<r<1 the Rényi entropy of X_z is K log 2+o(K). Indeed at least 2^K words each have mass ≥2^{−K+o(K)}, while the whole support has at most 2^{K+o(K)} words. Raising to r and using concavity for the upper bound gives the assertion. The limiting Shannon coefficient uses the mean sieve density; the Rényi bound here uses the largest admissible set. In particular the ratio of the Shannon to any such Rényi entropy is at most e^(−γ)+o(1), since K≥(1+o(1))B_H.

## Several observations of the same sieve

Choose a fixed number m≥1 and 1<A₁<⋯<A_m<∞. Observe the nested labelled sets at successive cutoffs H^{A_i+o(1)}. Conditional on S, the independent first-death model assigns each site to one of m+1 categories, with limiting probabilities

    π = (1−1/A₁, 1/A₁−1/A₂, …, 1/A_{m−1}−1/A_m, 1/A_m).

The exact finite category probabilities use the individual prime products. They stay bounded below for these fixed exponents. For any particular prescribed categorical assignment, condition the independent first-death time of each label on its required band. Within each band the largest conditional prime probability is O(1/H); labels in different bands cannot tie. Requiring no simultaneous death costs O_m(T²/H) in negative log. Once the times are distinct the same likelihood calculation as for one cutoff applies. Thus the actual probability of every categorical assignment differs from its independent product by exp(O_m(T²/H)). Singleton category marginals agree exactly. Taking divergence and averaging yields joint entropy

    (e^(−γ) Ent(π)+o(1)) B_H.

In particular the best m polynomial cutoffs have A_i=(m+1)/(m+1−i) and joint entropy (e^(−γ)log(m+1)+o(1))B_H. Any vector of fixed interior cutoffs has Ent(π)≤log(m+1), with equality only at these balanced exponents. The joint statement concerns labelled nested sets; a site's absence at the first observation is distinct from its later death.

At these same balanced cutoffs each feasible nested pattern has probability at least (m+1)^{−K+o(K)}. Indeed require its first observed set to survive the old rows, at subexponential cost by the companion proof. Every resulting old stock has ≤K sites. The s labels belonging to that first set have their prescribed later categories, and all other old sites are assigned to the first-death category. The uniform likelihood bound applies. Conversely, arbitrarily assigning m+1 categories to the K sites of a maximizing admissible tuple yields (m+1)^K different feasible nested patterns. Positive feasibility follows by the lower bound, or by prescribing that maximal old stock itself, then using sufficiently many independent primes in each band for the desired first deaths. The least joint-pattern probability is therefore (m+1)^{−K+o(K)}. This also proves optimality among all distributions on the same nested pattern space.

The total number of such labelled nested patterns is between (m+1)^K and P(w)(m+1)^K for any valid Hensley–Richards cutoff w: the first set lies in one of the low-prime stocks of size ≤K, and a categorical assignment to that stock describes the whole nested history. Hence at the balanced cutoffs each fixed Rényi order in (0,1) has joint entropy K log(m+1)+o(K).

## Evidence and scope

The W383 reviewer checked the labelled conditioning, the KL identity and both information-tail directions for one cutoff. The digital checker reconstructs the complete finite CRT laws for 48 choices of H,z, separately conditions on every eligible labelled stock, and verifies their integer mixture exactly. It verifies conditional first moments as integer identities. Natural-log Shannon entropy, half-order Rényi entropy and KL are reported to floating-point precision and check the finite chain inequalities. These computations supplement the asymptotic paper proof. None asserts a solution to the unrestricted growth of Y.

The random sieve model and extreme gaps are treated by W. Banks, K. Ford and T. Tao, [*Large prime gaps and probabilistic models*](https://doi.org/10.1007/s00222-023-01199-0). The variance used above is the classical reduced-residue moment upper bound of H. L. Montgomery and R. C. Vaughan, *On the distribution of reduced residues*, Annals of Mathematics 123 (1986), 311–333. See also the references and finite likelihood comparisons in SHARP-PHASE-MASS.md.
