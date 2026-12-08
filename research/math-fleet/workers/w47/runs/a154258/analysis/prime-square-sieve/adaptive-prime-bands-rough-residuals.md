# An adaptive congruence search on the original A154258 inputs

Let X tend to infinity and let m be a prime in (X,2X]. Set n=m²+u, where u=F_i+F_j²≤2m, i,j≥2 and at least one of F_i,F_j is odd. For every function Z tending to infinity with log Z=o(log log X), all but a vanishing fraction of these primes have the following property. For all but a vanishing fraction of their distinct eligible offsets u, **each supplied representation** yields at least (log X)^(2−o(1)) distinct odd integers r=n−F_s−F_t² different from m², strictly between (m−1)² and (m+1)², with no prime divisor at most Z. Both competing indices meet the original index and parity requirements.

A fixed-power version holds. Given 0<ε<1, there is δ>0 such that, for all sufficiently large X, at least a 1−ε fraction of primes in the interval have the same assertion for a 1−ε fraction of their eligible distinct offsets, with at least (log X)^(2−ε) candidates and cutoff Z=(log X)^δ. These are statements about rough integers. Their primality and the registered unbounded root are open.

## The deterministic space of competing offsets

Write α=(1+√5)/2 and K=log X/log α. Take integer indices K/6≤s≤K/3 and K/3≤t≤5K/12. Binet's bounds show F_s+F_t² ≤ O(X^(5/6))≤2X for large X. For each t the step F_(t+1)²−F_t² is bounded below by a constant times X^(2/3), greater than the full variation O(X^(1/3)) of F_s. Consequently all competing offsets in this rectangle are distinct. This rectangle also gives ≫(log X)² eligible distinct original offsets for every m: restrict, for example, to s not divisible by 3, which makes F_s odd. All eligible original i,j lie in a single deterministic box of O((log X)²) pairs, by exponential Fibonacci growth and m≤2X.

Protecting a prime q means requiring s≡i and t≡j modulo the Fibonacci period π(q). Then F_s+F_t²≡u modulo q, so r≡m² modulo q and q cannot divide r for prime m>Z. Preprotect every prime up to a sufficiently large fixed y₀, using their common period P₀, also a multiple of 3. This preserves the parity of both Fibonacci numbers. For q>5, π(q)≤2(q+1). Indeed, over the splitting field of x²−x−1 the roots are distinct. In the split case each order divides q−1. In the nonsplit case the roots are Frobenius conjugates and their product is −1, so both orders divide 2(q+1).

## Independent bands and the search

Partition (y₀,Z] at z_h=y₀^(a^h) for fixed a>1 sufficiently close to 1. Use h=1,…,H with the last right endpoint truncated at Z. For a fixed λ<1/2, say λ=1/4, choose a with 2 log a<λ and then y₀ sufficiently large. Mertens' prime reciprocal formula implies uniformly on these bands G_h that Σ_(q in G_h)2/(q−1)≤λ. Work first with root coordinates chosen independently and uniformly in the nonzero residue classes modulo each q≤Z. Hold X, i,j and the entire index tile fixed independently of these coordinates.

Give each band at most T_h=T₀+H−h attempts, for T₀≥1. A call B(h,A) takes the set A of named protected primes in higher bands. At h=0 use the lexicographically first pair in the fixed tile satisfying all named and baseline periods and having u'=F_s+F_t²≠u. At h>0 start a fresh empty list D. Call B(h−1,A∪D). Propagate a lower failure immediately. Otherwise test its candidate against the current band's coordinates. If every q passes, return that pair. If any fails, append the least failing q and retry, reporting failure if T_h tests all failed. Each fresh lower call sees only the names in A∪D and its own lower root coordinates. It does not read any higher residue values or earlier discarded search history. A protected prime cannot fail a test. The failing names on a transcript are therefore distinct. The procedure need not be efficient in X for the existence theorem.

The period cost along any *one active stack* is at most Pmax=P₀ ∏_(h=1)^H (2(z_h+1))^(T_h). The history of a returned lower call is discarded, so bounds multiply only over the current stack. Since log z_h increases geometrically and log z_H≤a log Z, the two convergent series Σ a^(−r) and Σ r a^(−r) give log Pmax≤C(T₀+1)log Z. Tile the search rectangle by disjoint integer squares of width at least 3 ceil(Pmax)+3, discarding incomplete boundary tiles. Every congruence class needed by the search has several representatives in each coordinate on each tile. Vary s with fixed t to avoid the single forbidden u'=u. The base call thus always succeeds. For the given choices below Pmax=o(log X), so the number of tiles is ≫(log X/Pmax)².

## Probability of failure

Let ε_h be the supremum of the failure probabilities over permitted *fixed* higher protected-name sets for one fixed original pair and tile. The bound is uniform over these pairs and tiles. ε₀=0. For any ordered transcript of r distinct band-h names q₁,…,qᵣ, first fix the full lower coordinate vector. By forcing the successive named protections, the candidate at each step is then fixed whenever the lower procedure succeeds. A failure at q requires m²≡u'−u modulo q, an event of probability at most 2/(q−1) in its unit coordinate. Drop the conditions that all smaller current-band tests passed and that the actual search followed this transcript. Independence across the specified distinct coordinates bounds the probability of all the necessary failures by ∏ 2/(q_j−1).

For a forced prefix, failure of the *next* lower call is determined completely by the lower coordinates and that fixed prefix. Multiplying by its indicator before integrating the preceding conditional bound therefore costs at most ε_(h−1) times the same product. This step permits the lower outputs to depend arbitrarily on the lower coordinates. Summing over prefixes of length 0≤r<T_h and over terminal transcripts of length T_h gives
     
    ε_h ≤ λ^(T_h) + ε_(h−1)/(1−λ),
    ε_H ≤ λ^T₀ Σ_(d=0)^(H−1) (λ/(1−λ))^d ≤ C₁ λ^T₀.

In particular the constants do not grow with the number of bands.

## Transfer to the original inputs

Let Q be the product of primes up to Z. By the Chebyshev bound log Q=O(Z)=o(log X) throughout both parameter ranges used below. By the Chinese remainder theorem the preceding independent experiment is uniform on the units modulo Q. The Brun–Titchmarsh inequality on (X,2X] bounds the number of actual root primes per unit residue by 2X/(φ(Q)log(X/Q)). By the prime number theorem the fraction of root primes occupying any selected unit set is thus at most (2+o(1)) times its uniform unit fraction. This one-sided estimate applies to the complete failure event, regardless of its complexity.

For log Z=o(L), L=log log X, take T₀=⌊√(L/log Z)⌋. Then T₀→∞, log Pmax=o(L), and the fraction of failing (prime root, original index pair, tile) triples is O(λ^T₀)=o(1), using the fixed bounding box for the original pair. For explicit bookkeeping call this upper bound η. Markov's inequality first discards at most η^(1/3) of roots where the fraction of failing (pair,tile) exceeds η^(2/3). On each remaining root it discards at most η^(1/3) of pairs where the failing tile fraction exceeds η^(1/3). Each remaining eligible pair thus gives a successful candidate on a 1−o(1) fraction of its (log X)^(2−o(1)) tiles. A distinct offset having even one discarded representation can be charged to a distinct discarded pair. The uniform lower bound on the number of eligible offsets established above absorbs this loss. The residuals across tiles are all distinct by rectangle separation. Both u and u' lie in [2,2m], giving m²−2m+2≤r≤m²+2m−2 and the claimed strict adjacent-square bounds.

For the fixed-power version, take T₀ a sufficiently large constant depending on ε and the absolute box/offset ratio, making the conversion losses just computed smaller than ε. Then choose 0<δ<1 with 2C(T₀+1)δ<ε/2. For Z=(log X)^δ the count of successful tiles exceeds (log X)^(2−ε) for large X, after absorbing fixed constants. Generalization from subsequences of dyadic X requires no further averaging, since the interval estimates are uniform as X tends to infinity.

## Scope and references

This handwritten argument strengthens the earlier every-root common-period construction (worker commit b3b9912120269495763cacd2b2d3d84506e85df5) on almost all original inputs. The periodicity and adjacent-square arithmetic have an existing Lean kernel receipt at 091e5960755f84b39dd822ca9770466713368e1f. The complete adaptive sieve is a mathematical argument, not an upstream Lean proof or primality certificate.

H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika 20 (1973), Theorem 2 (interval Brun–Titchmarsh). Olivier Ramaré et al., *The TME–EMT Wiki*, section on sieve bounds, gives the exact interval inequality: https://ramare-olivier.github.io/TME-EMT/Latex/booklet.pdf . Standard Mertens estimates for the reciprocal sum over primes and the prime number theorem are used as stated.
