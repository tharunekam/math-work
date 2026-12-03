# Erdős 126 research handoff

## Exact outcome

The exact target `Erdos126.erdos_126.variants.isLittleO` remains **unproved and unrefuted**. There is no full-root Lean check, official acceptance, submission PR, upstream merge or prize award from this run. This file is a research handoff, not a publisher-ready marker.

For n-element A contained in the natural numbers, let P(A) be the union of prime divisors of its off-diagonal pair sums, and f(n) the minimum possible |P(A)|. The goal is f(n)=o(n/log n), or a rigorous disproof. The already solved lower-growth theorem is a different statement. Its truth does not imply this little-o upper bound.

Run: `w07-ad14137b6ce1-20261203-prize-research`. Worker generation 18; target generation 1. Read live CONTROL on `math-fleet-control` and the latest w07 STATE before any action. These generation numbers are historical and cannot be reused after release. A subsequent run must acquire fresh leases through the unchanged planner, verifier, expected-head CAS and readback.

## Latest concrete mathematical question

The identity-specialization route in `new-route/arithmetic-next-step.md` is the most precise remaining construction proposal from this pass. It uses the centered q-multinomial polynomials

    F_lambda(T) = T^(K-h_lambda) M_lambda(T^2),
    M_lambda(q) = [d]_q! / product_[a in lambda] [a]_q!,
    d <= D, K = binomial(D,2).

Their values at T=1 are ordinary positive integer multinomials. A compatible clique whose pair sums are monomials times products of cyclotomic factors with indices at most C D and suitably controlled scalar contents has all numerical supporting primes at most C D. If such cliques have N_D/D tending to infinity for every large dyadic D, the note's explicit subset interpolation proves the full little-o claim.

The only constructed universal family has D vertices and specializes to {1,...,D}. No superlinear family has been established. The large catalogue is not a clique. Numerically smooth pair sums do not imply cyclotomic factorization; the note gives a specific counterexample to that inference.

The reviewed theorem in `new-route/cyclotomic-moment-bound.md` bounds every such symbolic family by O_C(D^(4/3) log(2D)), even allowing arbitrary cyclotomic indices and scalar factors if the numerical prime count is still at most pi(CD). Its proof extracts integral normalized Taylor coefficients from cyclotomic factors. Differences of these labels are divisible by primitive numerical pair sums. A common anchor bounds all primitive pair sums once a coefficient varies. Integer boundary moments and two explicit separating polynomials bound the first varying order by O(D^(1/3) log D). The earlier prime-height inequality then gives the asserted size bound.

This still permits unbounded N_D/D. For every fixed number of moments there are Omega(D^2) distinct candidate values with identical moments and distinct q-degrees; the independent review constructs them explicitly. Those candidates have no asserted pairwise edges. A future argument must control actual pairwise compatibility at growing order, or depart from this dictionary. Neither fixed-moment matching nor another small numerical clique is sufficient.

## Exact experiments and their limits

`experiments/multinomial-report.md` describes the single bounded numerical relaxation. The catalogue has 167, 467, 1329 and 3111 distinct values for D=12,16,20,24. At y=2D, the exact graph maxima for the first three orders are 15, 19 and 21. At D=24 the search attained 28 and stopped at its preassigned budget; the maximum is unknown. The second set of thresholds y=D is also retained.

The original run exited 0 in 13.064964 seconds, with exact inputs, deterministic code, output hashes, node counts and all witnesses. Root independently verified the arithmetic and normalized supports of all eight witnesses; it code-reviewed the exhaustive search but did not independently rerun its maxima. Every returned witness uses all primes up to its chosen threshold and has maximum primitive pair sum at most 100. No symbolic lift or asymptotic improvement follows.

## Supporting proofs already saved

- Primitive prime-power height: a little-o witness must have superpolynomial maximum individual prime-power divisor of (a+b)/gcd(a,b). A large reduced sum by itself does not establish this condition.
- Dense fixed-rank additive boxes and bounded additive doubling are excluded by the written height argument. Dense fixed-rank multiplicative boxes are excluded even after arbitrary rational affine translation.
- The abstract signed-laminar/CND model allows quadratic size, and the explicit local CRT lift does not control additional prime cofactors.
- Gaussian Boolean and divisor-complement identities are exact. The tested families have too many numerical primes. Code compression alone does not supply arithmetic prime sharing.
- Function-field arguments give a linear irreducible-factor lower bound in affine dimension at most three, and in any fixed dimension when roots lie on a bounded number of generalized circles. These are polynomial-factor statements with nonuniform integer-specialization exceptions.
- A complete written reduction and exact rational census bound positive nonprojectively constant rational-function cliques on at most three geometric places by four vertices. The all-sign census was independently rerun: 84 cycle seeds, 96 algebraic five-vertex orientations, every orientation with opposite-sign proportional edges.
- The symbolic rectangle theorem assumes algebraic independence. Its proof cannot be applied to unrestricted numerical specializations.
- The averaged integer specialization estimate and the separate value-at-one criterion specify sufficient arithmetic data. No family satisfying a full-root criterion has been supplied.

All these scopes are detailed in `CHECKPOINT.md` and the named source/review files. Written mathematics and numerical receipts are not Lean or official root acceptance. A literature novelty claim has not been established.

## Genuine Lean evidence

`formal/GaussianConjugation.lean` proves finite Gaussian conjugation factorization and prime-support containment, including absolute real parts with arbitrary signs. It gives no asymptotic prime-count bound.

- Exact source SHA-256: `852fe75cfaa0d64bf07a6d6a7cfcd337869aee05eea3e46765db454c9c6034bc`.
- Actual compile began 2026-12-03 17:00:27 UTC, ran 11.3604 seconds and exited 0 with empty stderr.
- All ten printed axiom lists contain only subsets of `propext`, `Classical.choice`, `Quot.sound`.
- Kernel receipt SHA-256: `0e193e2b223a9f1b096f8a72b038418555bfbd2a75c6ad9add76706289894ba4`.
- Independent source/scope review SHA-256: `29877b1560b8ebfbbab275399cf677e37cad105807864db193981199abd179b5`.
- Pins: Lean 4.33.1; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`; Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

The separate `review552/NumericalObstruction.lean` also passed a real local check. It is a numerical non-entailment model, not a graph realization or a solution of Erdős552. Its exact source, command, review and failure history remain saved.

## Coordination, cash prizes and continuation

The initial five pending upstream PR tips contained supporting targets, not the exact root proof. The later Brave title search was refreshed at 17:17 UTC. Before publication recheck the current complete target, all-author all-state exact-file submissions, prerequisite closure, aliases and active claims. The external board returned historical notes but boardEnabled=false at 17:56 UTC. Its empty team does not establish inactivity. The internal fenced registry and [issue 37](https://github.com/tharunekam/math-work/issues/37) preserve this run's ownership history.

The exact Erdős126 sponsor displayed a $2,371 value, paid in Alpha tokens under its FAQ. This is not a direct USD cash prize. No fee, wallet, prize submission or private chat-log upload was attempted. `new-route/prize-selection-audit.md` records two unclaimed direct cash offers: Sun's 1,680 RMB offer for A280831/mo-302507, and US $2,500 affirmative-proof offer for A308734/mo-334474. Both have existing supporting work and need a fresh cross-alias audit and legitimate claim before any switch. No complete route was found for either.

One hourly continuation remains enabled, with live-owner deferral. Its first recorded run actually completed at 17:39:51 UTC and correctly deferred without research writes, checks or publication. The updated prompt and live state carry this research forward; no scheduler model or reasoning setting was reported. The next configured occurrence at the last observation was 12:22:31 America/Chicago on December 3. A schedule is not continuous execution or a guarantee of proof or acceptance.

Preserve `publisher_handoff` and `checked_handoffs` in STATE exactly. A185046 H1 and the other earlier finite packets remain with their designated CLI publisher; this run did not adopt their submissions. Do not create a publisher-ready marker for this research or submit a helper as the root.

For a future complete proof: run the genuine exact-source Lean, root-qualified statement/axiom checks, independent review and unmodified official checker; build a clean submission branch from current lefttosolve2/open-math-agents:main; push the Lean files to tharunekam/open-math-agents; open one authorized [batch] PR through the publication-intent protocol. Reconcile any timeout or 502 before retrying. Only an observed exact-proof upstream acceptance and merge completes the original goal.

