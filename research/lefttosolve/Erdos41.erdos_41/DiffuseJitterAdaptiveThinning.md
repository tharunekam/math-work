# Diffuse jitter cannot be rescued by adaptive positive-density thinning

Erdős 41, worker w48. Research note, 2026-12-09. Written proof, using a published enumeration theorem. Not a Lean kernel receipt or a proof of the root. Latest remote STATE could not be fetched (GitHub HTTP 403 at 07:20 UTC); novelty relative to unpublished concurrent work is not certified. This addresses the adaptive thinning caveat in the preceding spectral/noise obstruction.

## 1. General occupancy envelope (allows dependent sites)

Let X_1,...,X_m be integer random variables in one deterministic interval I of N integers, exposed in their index order. Assume deterministic nonnegative envelopes b_i(x) such that for every x, almost surely

    P(X_i=x | X_1,...,X_{i-1}) <= b_i(x).

Write lambda = sup_x sum_i b_i(x). For any k-element set S of distinct integers,

    P(S subset {X_1,...,X_m}) <= product_{x in S} sum_i b_i(x) <= lambda^k.

Proof: if S occurs, there is an injection from S to the site indices with the prescribed outcomes. For any fixed injection, sort its site indices; repeated conditioning, removing its largest index first, bounds the joint probability by the product of the corresponding b_i(x). Sum over injections and then enlarge to all maps. No independence, identical distributions, or distinctness of the X_i is required. In particular, this holds for sequentially dependent perturbations with the stated conditional envelope. It also holds conditionally on a common external random environment if these deterministic bounds hold almost surely in that environment.

Let alpha be the maximum cardinality of a genuine B3 subset of the distinct realized values. By a union bound,

    P(alpha >= k) <= |Z^3_N(k)| lambda^k,

where Z^3_N(k) is the family of k-element B3 subsets of [N]. Translation of I to [N] preserves the property. The event accounts for ALL adaptive choices of a subset, including choices depending on the entire realization.

We use the following published bounds, not new estimates or formalized lemmas: Dellamonica Jr., Kohayakawa, Lee, Rödl, Samotij, *The number of B_h-sets of a given cardinality* (2017 manuscript), Theorems 1 and 4, https://www.ime.usp.br/~yoshi/MSs/B_h/B_h-sets.pdf, pp. 2–3. The total family has cardinality at most 2^(C_h N^(1/h)). For every epsilon>0 and sufficiently large N, the cardinality-k family is at most (N/k^(h-epsilon))^k when k>=N^(1/(2h-1)+epsilon). We only need h=3.

Thus for N<=D' m^3, write K=(log 2) C_3 (D')^(1/3), and

    P(alpha >= k) <= exp(K m) lambda^k.

If lambda=o(1), let L=log(1/lambda), for large m. For every fixed eta>0, taking k=ceil(eta m) gives a summable bound exp(Km-eta m L) as m grows. More quantitatively, k=ceil((K+2)m/L) gives exp(-2m), unless k>m in which case the event is impossible. When lambda=0 no nonempty realized support is possible. This yields alpha/m -> 0 almost surely for a sequence of such experiments, without requiring independence between experiments. The same argument with the cardinality-sensitive bound gives

    P(alpha >= k) <= (N lambda / k^(3-epsilon))^k

when k meets the stated threshold.

## 2. Local B3 density makes even slowly diverging noise fatal

Let a_1<a_2<... be a hypothetical genuine B3 parent with a_i<=D i^3. In fact only a uniform translated-window upper bound of the form |A intersect J|<=C (|J|+1)^(1/3) is needed here. For a B3 parent this follows by counting unordered triples with repetition of the s sites in J: binom(s+2,3) <= 3(|J|-1)+1 when J contains |J| consecutive integers. In particular s^3<=18|J|.

On a rank block of m sites with all ranks <=C0 m, suppose X_i is centered near a_i, with deterministic radius R_i>=1 and support |X_i-a_i|<=R_i; require R_i<=C1 m^3. Suppose each conditional point mass is <=C2/R_i. The constants are independent of the block and the history. Let R=min_i R_i. Then for any integer x,

    sum_i b_i(x) <= C2 sum_{j>=0} (# centers within 2^(j+1)R of x with radius in [2^j R,2^(j+1)R)) / (2^j R)
                  <= C3' R^(-2/3) sum_{j>=0} 2^(-2j/3)
                  = O(R^(-2/3)).

Use b_i(x)=(C2/R_i) 1_{|x-a_i|<=R_i}. Each group lies in an interval of at most 2^(j+2)R+1 integers. The argument does not require comparable radii, uniform jitter, monotone perturbed rows, or a common distribution. The values belong to an interval of O_D,C0,C1(m^3) integers. If R tends to infinity arbitrarily slowly along the blocks, Section 1 proves almost surely

    alpha=o(m), and alpha=O(1+m/log R).

In particular, no adaptive thinning can retain a genuine B3 subset of a fixed positive fraction of the sites (counting distinct values). This excludes more than the macroscopic noise considered in the previous broad-jitter argument: any divergent radius with a uniform conditional diffuse envelope fails, even if R=log log log m. The result applies unchanged after an arbitrary fixed positive integer dilation of the parent, with translated-window constants adjusted.

If R>=m^beta for fixed beta>0, the cardinality-sensitive estimate gives, for every delta>0,

    alpha <= m^(max(3/5, 1-2 beta/9)+delta)

almost surely for all sufficiently large m (trivial when the exponent is >=1). Indeed choose s=max(3/5,1-2 beta/9)+delta/2<1, k=ceil(m^s), then choose epsilon>0 sufficiently small that 3(1/5+epsilon)<s and (3-epsilon)s>3-2 beta/3. The probability is at most (C m^(-gamma))^k for some gamma>0, a summable bound. Changing fixed constants in the ambient bound does not affect the exponent. This is an upper bound, not a sharp exponent claim for the nonuniform jitter model.

## 3. Infinite consequence and arbitrary post-selection collision costs

Suppose the radius and conditional assumptions hold for a single infinite sequence, with R_i->infinity and R_i<=C i^3. Apply Section 2 to the disjoint blocks of indices 2^j,...,2^(j+1)-1, conditioning if needed on earlier blocks. Almost surely their maximum B3 cardinalities are o(2^j). A B3 subset of the values of the first 2^J sites has at most the sum of those block maxima, which is o(2^J): assign each selected distinct value to its first realizing site. Monotonicity handles arbitrary prefixes.

For a physical counting conclusion, add the no-return condition X_i>=c a_i for a fixed c>0 for all sufficiently large i. This holds, for example, for |X_i-a_i|<=eta a_i with eta<1. Since B3 counting gives a_i >= i^3/18 for positive a_i, any X_i<=H then has i<=O(H^(1/3)), except finitely many sites. Every B3 subset B of the perturbed row, simultaneously, therefore satisfies

    |B intersect [1,H]|=o(H^(1/3)).

Without the no-return condition the proof supplies a rank-prefix conclusion only; very late sites could enter earlier physical windows.

There is also a quantitative hereditary collision conclusion. For any subset T of distinct output values, define e(T) to count distinct supports of nontrivial equal triple sums after cancellation of common terms. The collision-support hypergraph has edges of size 3 through 6: size 1 is impossible, and size 2 would force two distinct integers equal because each residual side has the same positive cardinality. A subset is B3 iff it contains no such edge (pad a residual equality with a common site if necessary). Let t=|T| and alpha bound its independence number, e.g. the maximal B3 subset of the entire block. Independently retain each site of T with probability p<=1. Delete one site from each surviving edge. The expected remaining size is at least pt-e(T)p^3, so

    alpha >= pt-e(T)p^3.

If 0<2 alpha<=t, substitute p=2 alpha/t to obtain

    e(T) >= t^3/(8 alpha^2).

Consequently, uniformly over every adaptive choice of T with |T|>=eta m for fixed eta>0, almost surely e(T)=Omega_eta(m (log R)^2) as R->infinity under Section 2. Here R=O(m^3) ensures m/log R grows. For polynomial R use the previous alpha exponent to obtain e(T)>=Omega_eta(m^(3-2s)) for any s>max(3/5,1-2 beta/9) with s<1. If no such T exists the universal statement is vacuous. In particular no post-selection of positive rank density has O(m) primitive collision supports. The same holds along dyadic blocks and extends to linear-size subsets of full prefixes by the prefix alpha=o(m) result (superlinear, with no asserted log rate if early radii grow irregularly).

## 4. Required correlation cost even without conditional diffuseness

Drop the conditional envelope assumption. Let P be an arbitrary joint law of the block outputs with the same support and point-mass bounds imposed only on the one-site marginals. Let Q be the product of those marginals. Section 2 applies to Q. Put E={alpha>=ceil(eta m)}, with eta>0 fixed, and u=P(E). By the log-sum inequality (coarse-graining to the event and its complement), the relative entropy satisfies

    D(P||Q) >= u log(1/Q(E)) - log 2
             >= u ((2/3) eta m log R - O(m)) - log 2.

If Q(E)=0 then P(E)=0 because P is absolutely continuous with respect to its product marginals on a finite space. The total correlation D(P||Q) equals sum_i H_P(X_i)-H_P(X_1,...,X_m), with natural logarithms. Thus if positive-density B3 thinning is possible with probability bounded away from zero, the joint noise must lose order m log R of entropy relative to independent noise with the same marginals. In particular, a family of correlated perturbations with total correlation o(m log R) cannot retain a fixed fraction with probability bounded away from zero. If the stronger bound D=o(m log R) is known, the displayed inequality gives P(E)=o(1); this alone is not summable and does not justify an almost-sure statement.

For comparable equal radii R_i=R and a law preserving all m distinct B3 sites almost surely, H(X_i)<=log(2R+1), and setting eta=u=1 yields

    H_P(X_1,...,X_m) <= (1/3)m log R + O(m).

This last bound also follows directly without probability: there are at most exp(O(m)) B3 output sets in the ambient cubic interval, and for each fixed output set there are at most O(R^(1/3)) possible origin indices per output value by the translated-window bound. The count of labelled B3-preserving outputs is therefore at most exp(O(m)) R^(m/3). The entropy argument covers arbitrary adaptive thinning, while this direct count assumes distinct outputs and no thinning. No claim of sharpness is made.

## 5. Scope and remaining root obstruction

The earlier bounded independent jitter proof concerned preservation of B3 at a fixed bounded radius, so there is no conflict with this result. The entropy argument proves that a growing, conditionally diffuse perturbation cannot be salvaged by positive-density adaptive thinning or linear-collision extraction. It leaves genuinely correlated or adaptive encodings where the conditional mass envelopes fail, fixed-range perturbation, and arbitrary deterministic B3 rows untouched. In particular it cannot infer that the original parent is impossible: its deterministic law has no vanishing occupancy envelope. This is a route exclusion, not a proof or disproof of Erdős 41, nor a substitute for the pending pinned Schur/counting-price checks.
