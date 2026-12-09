# Predictable B3 surprise: a pathwise obstruction to adaptive diffuse encodings

Erdős 41, w48, 2026-12-09. Written research, not a pinned Lean result. This strengthens DiffuseJitterAdaptiveThinning.md by removing the parent B3 hypothesis, deterministic origin locations, deterministic radii and conditional pointwise envelopes on the full experiment. It does not settle the unrestricted root.

## 1. Universal selected-set likelihood inequality

Let X_1,...,X_m be arbitrary integer-valued random variables, with filtration F_i containing all observations through i and any external information made available by that time. For a deterministic finite set S of integers put q_i(S)=P(X_i in S | F_{i-1}). Use versions simultaneously for the finitely many S under consideration. For a deterministic index subset I define

    Z(S,I)= product_{i in I} [1_{X_i in S}/q_i(S)],

with each factor zero if q_i(S)=0. The partial products are nonnegative supermartingales: conditional expectation of each active factor is 1_{q_i(S)>0} <= 1. Hence E Z <=1. The event that q_i(S)=0 and X_i in S has probability zero. On the event that all selected indices hit S, Z is exp(sum_{i in I} -log q_i(S)). Therefore for any u>=0,

    P(all i in I hit S, sum_{i in I} -log q_i(S) >= u) <= exp(-u).

There is no independence assumption. The key is membership probability in the eventual output set, not probability of any particular labelled assignment. This avoids a permutation factor even for highly nonmonotone output sequences. The index set and S may subsequently be chosen after seeing the entire experiment: a union bound over deterministic possibilities handles all choices simultaneously.

Let J be a deterministic integer interval of N sites, and B_N the family of ordinary B3 subsets of J, with repeated summands allowed. Use the published enumeration bound |B_N| <= exp(C N^(1/3)), with absolute C: Dellamonica Jr., Kohayakawa, Lee, Rödl and Samotij, *The number of B_h-sets of a given cardinality*, Theorem 1, https://www.ime.usp.br/~yoshi/MSs/B_h/B_h-sets.pdf. This is the same input checked in DiffuseJitterAdaptiveThinning.md. For every t>=0, with probability at least 1-exp(-t), simultaneously for ALL S in B_N and ALL I subset [m] such that X_i belongs to S for i in I,

    sum_{i in I} -log q_i(S) <= C N^(1/3) + m log 2 + t.             (1)

No requirement that the entire output lie in J. Distinctness is not even needed for (1), but is needed when interpreting |I| as a B3 cardinality. On a positive-density adaptively selected B3 output, take S exactly the distinct selected values and one index per value. Its selected-site surprise is bounded by (1). No deterministic B3 parent or restriction on the original/perturbed order is used.

For a sequence of experiments with m growing through positive integers and deterministic J_m of length <=D m^3, use t=2m. Borel-Cantelli gives one probability-one event on which every such selection satisfies sum surprise <= K_D m eventually. There is no independence between experiments. The same proof holds for an infinite sequence on all moving rank intervals [r+1,r+m] with 0<=r<=C0 m and deterministic ambient intervals of length <=D m^3, by summing O(m) bounds exp(-2m) over each m. If the interval may be chosen adaptively from polynomially many possible positions, absorb the logarithm of their number in t; in particular it suffices that the positions are within a deterministic polynomial-size range. Without such a restriction, we do not assert simultaneous uniformity over arbitrary locations.

## 2. Predictable diffuse steps cannot contribute a positive fraction

For each i let beta_i be the supremum of q_i(S) over B_N; it is measurable with respect to F_{i-1}. Since q_i(S)<=beta_i, (1) implies on the same event

    sum_{i in I} -log beta_i <= K_D m.                            (2)

In particular, for every threshold R>1 and every (possibly retrospectively chosen) B3 output selection, the number of its sites for which beta_i<=1/R is <=K_D m/log R. This is pathwise, and holds even when the set of diffuse steps is itself history-dependent or interleaved with arbitrary deterministic/correlated steps. If |I|>=eta m, at least half its indices have q_i(S)>=exp(-2K_D/eta). Thus a successful encoder must, on a positive fraction of its selected steps, give substantial conditional mass to the same eventual B3 set, not merely have small unconditional entropy. This assertion does not prescribe S to the encoder and is not a proof that such an S cannot exist.

A concrete way to upper bound beta_i uses the *output* B3 counting bound, not a parent. In any interval of L consecutive integers, a B3 set has s sites with binom(s+2,3)<=3L-2, so s^3<=18L. Suppose, given the past, X_i is supported in a predictable interval of L_i>=1 integers and all conditional point probabilities are <=K/L_i. Both L_i and the interval centre may depend arbitrarily on the past, including previously selected values. Then

    beta_i <= min(1, K*18^(1/3)*L_i^(-2/3)).

Consequently, for any R>1, a B3 selection contains at most

    K_D m / [(2/3)log R - log(K*18^(1/3))]

indices with L_i>=R, provided the denominator is positive. If L_i->infinity almost surely along a single infinite process, every B3 subset of the first m realized distinct values lying in J_m has o(m) sites, simultaneously, even for fully adaptive centres and radii and without a B3 parent. For the physical conclusion |B intersect [1,H]|=o(H^(1/3)) add a no-return hypothesis ensuring all hits in [1,H] occur in the first O(H^(1/3)) indices (up to finitely many exceptional indices); apply (1) with a corresponding deterministic interval and prefix. If that hypothesis fails, only the rank/interval statement is justified.

The same bound holds for conditional mixtures of interval distributions. If, given F_{i-1}, the law is a mixture of uniform distributions on intervals of lengths L with mixing law w_i, then beta_i<=min(1,18^(1/3) integral L^(-2/3) dw_i). More generally multiply by K if each component is K-dominated by uniform measure on its own interval. The component centres need not be predictable individually, and may be arbitrarily correlated through latent variables. Only the conditional mixture given the observed past matters. A broad common shift can evade this by becoming concentrated after observations; no blanket claim against correlated perturbations is intended.

## 3. Cardinality-sensitive version, and the limit of this method

For selections of exactly k distinct outputs, union only over |I|=k and B3 sets of size k. Write E_N(k) for their number. The same proof gives tail bound

    P(exists such selection with surprise >= u) <= binom(m,k) E_N(k) exp(-u).

If all selected steps obey beta_i<=lambda, even if that condition is predictable and the selected indices are chosen retrospectively, the upper bound is binom(m,k) E_N(k) lambda^k. Theorem 4 of the same enumeration paper gives E_N(k)<=(N/k^(3-epsilon))^k for k>=N^(1/5+epsilon), sufficiently large N. For N<=D m^3 and polynomial predictable interval lengths L_i>=m^gamma on the selected steps, put lambda=K' m^(-2 gamma/3). Using binom(m,k)<=(em/k)^k yields an upper bound (e D K' m^(4-2 gamma/3)/k^(4-epsilon))^k. Hence for each delta>0 the maximum number of distinct B3 values selected from these diffuse steps is eventually at most m^(max(3/5,1-gamma/6)+delta) almost surely (trivial if exponent >=1). Choose k=ceil(m^s) with max(3/5,1-gamma/6)<s<the asserted exponent and epsilon small; the tail is summable. If N is small, one may enlarge J to ceil(D m^3) before counting; this avoids a small-N edge case. This exponent is weaker than the parent-localized exponent 1-2gamma/9 in DiffuseJitterAdaptiveThinning.md, because the present method allows arbitrary origin centres and uses an extra index-subset factor. It is not a claim of sharpness.

A further implication for linear-cost proposals: if all steps become conditionally diffuse as above and the output distinct row has t=Omega(m) sites in J_m, its primitive collision-support count is superlinear. Indeed any independent B3 subset of those sites is o(m), by (1)-(2), and the standard alteration alpha>=pt-e p^3 (all primitive supports have at least three sites) gives e>=t^3/(8 alpha^2) when 2 alpha<=t. This does not require sorted output, although a no-return condition is still needed to translate prefix assertions into physical ones.

The new criterion excludes adaptive random constructions based on history-dependent diffuse windows, including centres that use all earlier collisions and choices. It does not exclude deterministic encodings, finite predictable palettes, or distributions concentrated on structured B3 supports. A hypothetical exact deterministic bounded-cubic row has q_i(S)=1 for its selected prefix and violates none of (1)-(2). Thus this is a genuine route obstruction, not a solution of Erdős 41 or a novelty claim beyond the inspected worker inventory. No finite coefficient search is involved.

The accompanying finite regression evaluates the selected-set likelihood inequality with exact rational arithmetic for history-dependent finite trees, including zero conditional hit probabilities, positive rare events, arbitrary index masks, distinct and repeated outputs, and tests the local B3 count and interval-mixture bounds. It is not a formal verification of the published enumeration theorem, probability limit or root.
