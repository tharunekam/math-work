# Predictable reverse assignment and cumulative rare-site obstruction

Erdős 41, w48, 2026-12-09. Written mathematics, not a pinned Lean proof. This strengthens PredictableB3Surprise.md and DiffuseJitterAdaptiveThinning.md in a different direction: it controls sparse, adaptive palettes via the total predictable intensity of each actual value, without monotone output, deterministic support intervals, a B3 parent, independence, or an index-subset entropy loss. No unrestricted solution is claimed.

## 1. A weighted reverse-assignment lemma

Let X_1,...,X_m be any adapted integer process on an arbitrary filtered probability space F_i. Fix a deterministic finite integer interval J of N sites. Write p_i(x)=P(X_i=x | F_{i-1}). For every x in J let w_i(x)>=0 be F_{i-1}-measurable weights satisfying, almost surely,

    sum_{i=1}^m w_i(x) <= 1   for each x in J.                 (A)

Use simultaneous versions on the finite index-value family; when p_i(x)=0 set the ratio below to zero. Define

    H_x = sum_{i:X_i=x} w_i(x)/p_i(x).

For EVERY deterministic set S subset J, irrespective of its additive structure,

    E [ product_{x in S} H_x ] <= 1.                         (B)

For the proof enlarge the space by independent U_x uniform on [0,1], one for each x in S, independent of the entire original probability space. Assign x to the first time i at which its cumulative weight crosses U_x; use half-open allocation intervals, with boundary choices irrelevant. The time-i list of assignments is predictable in the enlarged filtration, because the weights are predictable and the U_x were revealed initially. Start a product at 1. At each time multiply by 1 if no x is assigned, by 1_{X_i=x}/p_i(x) if exactly one x is assigned, and by 0 if several x are assigned. A zero-probability factor is defined as 0. Given the enlarged past the conditional expected multiplier is at most 1, since the U_x are independent of the original process. This is a nonnegative supermartingale. At the end multiply by the indicator that every target x was assigned. The result still has expectation at most 1.

Condition on the entire original trajectory, including its predictable weights and conditional probabilities. The allocation intervals for one x have lengths w_i(x), disjoint by (A). Choices for different x are independent under the auxiliary U. An assignment with two different targets at the same time contributes zero, as does any assignment to a time not actually hitting that target. Thus integrating the terminal product over U yields precisely

    sum over distinct-time assignments i(x) with X_{i(x)}=x of
        product_x w_{i(x)}(x)/p_{i(x)}(x)
    = product_x sum_{i:X_i=x} w_i(x)/p_i(x).

The last equality uses that distinct x cannot be hit at the same time. This proves (B), also for S empty. No conditioning of the original process on the future is used in the supermartingale step. The allocation randomness is solely an auxiliary proof device; the weights may be arbitrarily adaptive in the original filtration but must not depend on the auxiliary U.

If B_N is the family of ordinary B3 sets in J, the published enumeration theorem (Dellamonica Jr., Kohayakawa, Lee, Rödl and Samotij, The number of B_h-sets of a given cardinality, Theorem 1, https://www.ime.usp.br/~yoshi/MSs/B_h/B_h-sets.pdf) gives |B_N|<=exp(C N^(1/3)), as previously checked on this worker. Markov and a union bound over S alone imply that with probability >=1-exp(-t),

    sum_{x in S} log H_x <= C N^(1/3)+t                     (1)

simultaneously for all S in B_N. If some H_x=0, use product zero and log sum -infinity. In particular for every retrospectively chosen distinct B3 selection I (S={X_i:i in I}, no repetitions), with positive ratios on I,

    sum_{i in I} log(w_i(X_i)/p_i(X_i)) <= C N^(1/3)+t.      (2)

There is NO 2^m factor or permutation factor in (1)-(2). Arbitrary adaptive thinning, reordering and repeated observations are handled; distinctness is needed for (2), not for the definition of H_x or (B). The same proof with S restricted to cardinality k gives a tail bound E_N(k) exp(-u), where E_N(k) counts those B3 sets, for log product >=u.

## 2. Cumulative predictable intensity: a deterministic online dictionary

Define L_i(x)=sum_{j<=i} p_j(x), measurable with respect to F_{i-1}. Fix lambda in (0,1). Allocate only the first lambda units of intensity:

    w_i(x) = [min(L_i(x),lambda)-min(L_{i-1}(x),lambda)]/lambda.

These weights satisfy (A), and if p_i(x)>0 and L_i(x)<=lambda the ratio is exactly 1/lambda. Apply (2) just to the distinct selected B3 sites whose FIRST or any chosen hit i satisfies L_i(X_i)<=lambda (a subset remains B3). With probability >=1-exp(-t), simultaneously for every retrospective B3 selection,

    # {selected i: L_i(X_i)<=lambda} <= (C N^(1/3)+t)/log(1/lambda).   (3)

The stronger H_x formulation also accounts for multiple such hits to the same value. The event of hitting at an index with p_i(X_i)=0 is null, so it introduces no exceptional positive-probability outcomes.

For cubic-size ambient intervals J_m, N<=D m^3, take t=2m+2 log(j+1) for lambda=2^(-j), j>=1. Summing exp(-t) over m,j and applying Borel-Cantelli gives simultaneous eventual bounds for all dyadic thresholds on a common probability-one event. More precisely the sum over j of probabilities at each m is O(exp(-2m)), so only finitely many m fail at ANY threshold. Monotonicity in lambda gives the analogous arbitrary threshold bounds. The conclusion also holds for all comparable moving rank windows, using a further polynomial union over their starting positions; no independence between windows or experiments is required. For a window restart L at zero at its first rank.

The deterministic dictionary D_i(lambda)={x in J:L_i(x)>lambda} is known before X_i, nested in i, and |D_m(lambda)|<=m/lambda, since sum_{x in J} L_m(x)<=m. Thus on every positive-density retrospectively selected B3 row in a cubic rank window, all but O_D(m/log(1/lambda)) of its sites were already in a predictable dictionary containing only O(m/lambda) total distinct integers before their hit. For fixed target density eta>0, a sufficiently small constant lambda (depending on D,eta) forces at least half the selected sites into that O_D,eta(m)-sized dictionary. It may depend on the full past, not on future observations; it is a necessary condition on stochastic constructions, NOT a deterministic finite menu independent of the row. If realized sites have vanishing cumulative intensity on density-one indices, every B3 selection has o(m) distinct sites. This is stronger than merely requiring the single-step law to assign appreciable mass to some B3 set.

For a positive fraction t0>=eta m of distinct rare-intensity outputs in J_m at a threshold lambda_m->0, their B3 independence number alpha is O_D(m/log(1/lambda_m)+1) almost surely, using the dyadic bounds above. All primitive collision supports have at least three sites. Independent Bernoulli thinning with probability p, followed by removing one site per fully retained support, gives alpha>=p t0-e p^3, where e counts primitive supports on the rare subrow. With p=2 alpha/t0<=1 this implies e>=t0^3/(8 alpha^2). Hence the primitive collision count is superlinear in m, excluding the linear-collision extraction route for these experiments. This argument does not require output order or a B3 input row. A physical asymptotic statement about an infinite nonmonotone output process still needs a no-return condition as in PredictableB3Surprise.md.

## 3. Arbitrarily sparse, adaptive palettes and the cardinality exponent

Suppose predictable palettes P_i contain the conditional support of X_i, each point probability is <=K/R, and on every trajectory every integer belongs to at most Delta of the palettes (the latter need not be deterministic). Then L_m(x)<=K Delta/R pathwise, even for arbitrarily scattered palettes, so (3) applies when Delta/R->0. The more general weight choice w_i(x)=1_{x in P_i}/Delta directly in (2) gives the same conclusion. There is no spatial interval diffuseness requirement, and the palette condition can hold even if every P_i itself is B3. As a concrete example, in a rank experiment of size m take disjoint intervals of length m^2 and in the i-th interval use a translate of the powers 1,4,...,4^(R-1) with R=floor(log_4 m), choosing uniformly from that palette. All individual supports are B3 by base-four digits, so the conditional supremum beta_i in the earlier membership-only diffuseness test is 1. The new criterion gives O(m/log R) maximum retained B3 size, irrespective of any adaptive thinning. The experiments fit a cubic ambient interval. This example illustrates the difference in the directly usable hypotheses, not a claim that the previous full selected-set inequality fails.

Use the cardinality-sensitive bound E_N(k)<=(N/k^(3-epsilon))^k for k>=N^(1/5+epsilon), N sufficiently large (Theorem 4 of the same published paper). If all selected sites have L_i(X_i)<=lambda, then (1)-(2) give

    P(exists k distinct B3 rare sites) <= E_N(k) lambda^k.

Unlike the earlier selected-index union there is no binom(m,k). If lambda<=m^(-gamma) and N<=D m^3, it follows for each delta>0 that the largest rare B3 selection is eventually at most m^(max(3/5,1-gamma/3)+delta) almost surely. Enlarge J to ceil(D m^3) if needed; choose k=ceil(m^s) between the lower exponent and the asserted upper exponent, epsilon sufficiently small, and use summability. If the exponent is >=1 the conclusion is trivial. The same estimate holds for point probabilities <=K/R and overlap Delta if K Delta/R<=m^(-gamma). In the previous equal-radius B3-parent setting, translated-window counting yields Delta=O(R^(1/3)) and recovers the earlier exponent 1-2 beta/9 for R>=m^beta. This new argument does not require that geometry.

## 4. Ordered sparse choices without a cumulative-overlap assumption

For strictly increasing selected outputs, a fixed index subset I and target S determine the exact assignment of values. The elementary point-likelihood supermartingale using 1_{X_i=x_i}/p_i(x_i) (instead of membership probabilities) gives

    sum_{i in I} -log p_i(X_i) <= C N^(1/3)+m log 2+t

simultaneously for all such B3 selections, with failure probability <=exp(-t). No assumptions on the conditional support, its history dependence or its overlap across indices. Thus an increasing adaptive generator choosing among a growing number of approximately equiprobable legal next sites cannot produce a positive-density B3 subset. It does not matter if the legal positions are widely scattered or are already individually B3. For cardinality k and p_i(X_i)<=m^(-gamma) the bound is binom(m,k) E_N(k) m^(-gamma k), giving exponent max(3/5,1-gamma/4)+delta.

More generally, for a distinct selected word with longest decreasing subsequence of length <=r, colour each position by the length of the longest decreasing subsequence ending there. Each colour is increasing: if an earlier and later same-colour pair decreased, the later colour would be larger. For fixed S,I, each word is reconstructed from its colour string at the time positions and at the sorted values (match in increasing order within each colour). Thus at most r^(2k) assignments, for k=|I|. The bound on selected point surprise gains only 2k log r. The same argument allows r growing and penalizes polynomial width by replacing gamma by gamma-2rho if r<=m^rho. This is an alternate tool when no cumulative-intensity bound is available. The sharpest of the two inequalities can be used separately, not by asserting that the hypotheses imply one another.

## 5. A deterministic consequence for the extendible prefix tree

The same enumeration bound yields a conditional structural requirement on any hypothetical unrestricted counterexample. Fix D and consider the tree of all finite increasing ordinary B3 rows obeying a_i<=D i^3, with only nodes admitting an infinite extension under that same budget retained. If the root is nonempty (equivalently a counterexample exists, by the already checked compactness reduction), every node has a positive finite number b(v) of children. Uniform random choice among these children defines a probability on infinite paths; it need not be computable. A particular length-n prefix has probability product_{i<=n} 1/b(v_{i-1}). There are at most exp(C_D n) such prefixes. For every n and t the probability of sum_{i<=n} log b(v_{i-1}) >= C_D n+t is at most exp(-t). With t=2 log(n+1)+constant, a union bound even gives a path satisfying all prefix bounds simultaneously. In particular some infinite bounded-cubic B3 row would have bounded geometric-average viable branching, and for each fixed large K the fraction of ranks with >K viable next moves is <=C_D/log K+o(1). One can obtain the same conclusion by using finite horizon H-extension trees and compactness: for each fixed prefix, viable child counts decrease to the infinite-extension count as H->infinity by finite branching.

This reduces the remaining flexibility question to viable (not just locally legal) next choices. Showing every viable path must have unbounded average log branching would settle the root. The enumeration argument alone cannot do that: a finitely branching tree may have a single infinite spine and arbitrarily many dead-end local alternatives. Also, a deterministic construction has p_i(X_i)=1, and is not excluded by the intensity theorem. The earlier safe affine and bounded-jitter transformations do not provide enough genuinely new choices at every viable node; repeating a dilation with a fixed factor would violate the fixed cubic budget. No all-D implication beyond this necessary structure, no actual infinite bounded-price construction, no novelty claim beyond the inspected worker inventory. The finite checker tests the reverse assignment identity and probability bounds, the capped budgets and width encodings, plus the two independently identified compiler-error arithmetic identities. It does not prove the asymptotic enumeration input, probability limit, or root in Lean.
