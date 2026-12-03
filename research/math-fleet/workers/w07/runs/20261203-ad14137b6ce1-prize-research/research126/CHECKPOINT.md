# w07 research checkpoint: Erdős 126 little-o variant

Run: `w07-ad14137b6ce1-20261203-prize-research`. Worker fence 18; exact-target fence 1.

## Status

**Research in progress. The root is not proved or refuted. No root checker acceptance, submission PR, upstream merge, or prize award is claimed.**

The exact target is `Erdos126.erdos_126.variants.isLittleO`. For an n-element set A of natural numbers, count the distinct prime factors of all off-diagonal pair sums. The function f(n) is the least possible count. We seek f(n)=o(n/log n), or a rigorous disproof of that exact assertion. The original lower-growth question has already been solved and is not this target.

The fleet claim was acquired through the unmodified coordination planner, proposal verifier, expected-head CAS, and readback. The public claim and nonoverlap evidence are in `claim-receipt.json` and `scout/`. Five pending PR tips were fetched and individually checked; none contains the exact root proof file. Supporting reductions and leaves remain with their authors.

A separate Conjectures.io page advertised a $2,371 bounty for this exact variant when checked on December 3, 2026. Its amount and acceptance terms are external and are not guaranteed. The $250 historical prize displayed on Left to Solve belongs to the solved main problem.

## Research division

1. Construction: seek arbitrarily large pair-sum cliques with asymptotically fewer supporting primes than the interval construction. A valid family must include interpolation to all sufficiently large cardinalities.
2. Obstruction: investigate lower bounds strong enough to refute the little-o statement and prove exact finite obstructions to proposed construction classes.
3. Computation: discover and exactly certify structural examples that might admit a scalable proof. Bounded computation alone does not settle the asymptotic statement.
4. Root: source-faithfulness review, cross-checking candidate arguments, coordination, saved progress, and exact Lean verification when a mathematical route is complete.

The first common obstruction is that bounding every gcd-reduced pair sum by o(n) cannot work: the Graham gcd theorem forces a reduced ratio at least n for some pair. This is a literature-dependent route screen, not a new solution. The completed arithmetic-progression analysis is now subsumed by the stronger fixed-rank results below. Existing S-unit reductions and finite clique scans do not constitute the required result.

## Runtime

The isolated runtime pins Lean 4.33.1, Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. `runtime/` contains setup receipts and the read-only shared-cache wrappers. The compatible shared cache became available at approximately 16:08 UTC. The normal wrapper then ran successfully; no foreign process, lock, or cache was modified.

## Supporting approach audit

`review552/` is a separate numerical-implication audit made before the exact-target claim. It is not work on an owned Erdős 552 root and is not a graph realization or a solution of that prize problem. The exact current Lean source SHA-256 is 1581c164c0faaaf3ffca086c6daa22453db6f74609ab4dd0811ade9a2fd8819f. It compiled with exit 0 on 2026-12-03 starting 16:10:38 UTC; all ten printed axiom lists contain only propext, Classical.choice and Quot.sound. The only change after independent mathematical review added the missing Mathlib.Data.Nat.Prime.Basic import; removing that import exactly reproduces the independently reviewed body hash. The new verification-followup.json binds source, receipt and prior independent review. Earlier lock-busy and missing-import failures are preserved.

## Publication gates

Only a complete proof or disproof of the root advances to a clean submission. Recheck exact target status, current competitors and pending PRs; compile the exact bytes with allowed axioms; run unmodified official lint/check tools against current canonical prerequisites; prepare a clean branch based on lefttosolve2/open-math-agents:main; publish only submission files through tharunekam/open-math-agents and a [batch] PR. After any timeout, reconcile existing PRs before retrying. Record completion only on verified upstream merge.

Existing `publisher_handoff` and `checked_handoffs` in w07 STATE.json are preserved and remain assigned to their existing CLI publisher. This run does not duplicate those submissions.

## Second checkpoint: substantive results

The full little-o root remains unresolved. Three agents configured as gpt-6.2-astra with ultra reasoning investigated and cross-reviewed the following results. These new Erdős126 arguments are handwritten mathematics and exact computation unless a separate exact Lean receipt explicitly says otherwise; none is an official root acceptance.

### Primitive prime-power height obstruction

For n distinct positive integers A and k supporting primes, let Q be the maximum prime-power divisor of a primitive pair sum (a+b)/gcd(a,b). Put S_n = sum over odd primes p<2n−1 of (n−(p+1)/2) log p. The independently reviewed argument gives

    S_n < k[(n/2) log Q + n log(2n)],   S_n ~ n².

Thus k=o(n/log n) would require log Q/log n→infinity. The proof compares the positive logarithm of the product of pair-sum/difference ratios with its prime valuations. At each depth opposite residue classes of sizes x,y contribute (x+y−(x−y)²)/2≤(x+y)/2. Absent small primes force equal-residue collisions and negative valuation contributions. See construction/NONLINEAR.md and obstruction/height-audit.md for exact quantifiers, stronger summed-prime-power bounds and hereditary consequences.

This closes all fixed periodic residue filters for the root, with an absolute positive coefficient bound, including correlated composite moduli. The exact periodic LP experiments are supporting checks, not the proof of that universal statement.

### Bounded additive doubling obstruction

The independently reviewed fixed-rank-boxes.md proves a lower bound c(d,C)n/log n for any set contained densely in a fixed-dimensional integer arithmetic box of volume at most Cn, without assuming the box parametrization is proper. Full-dimensional p-power level sets are controlled by lattice-index simplex volume; lower-dimensional sets give many short difference vectors whose total weighted prime divisibility is bounded by their logarithmic heights. This forces polynomial primitive height in a hypothetical little-o sequence, contradicting the first theorem. Freiman's theorem then gives the same obstruction for |A+A|≤K|A| with fixed K.

Hence any actual little-o construction must have unbounded additive doubling; the hereditary argument also forces vanishing normalized additive energy. This is an obstruction to a broad class, not a disproof for arbitrary A. Research continues on genuinely nonperiodic, high-height families and possible height-independent lower bounds.

### Exact computations and algebraic route audits

experiments/REPORT.md records 316,474 periodic support patterns across 28,864 symmetry orbits with exact rational LP dual checks at moduli 6,10,12,14,15,18; it also records S-unit anchor clique searches, their externally established completeness inputs, and their restricted scope. These finite results do not settle the root.

construction/NONLINEAR.md proves that direct rationally rescaled Cartesian tensor amplification fails by a rank 4 versus rank 2 minor, and that reciprocal-exponential families have linearly many supporting primes by primitive-divisor arguments. Those arguments are credited to their classical ingredients and are not advertised as a novelty-certified literature result.

### Continuation and claims

A private lookup found no pre-existing w07 automation. One hourly w07 continuation task was created successfully, with a live-ownership guard that quietly defers to this foreground run or any later valid owner. It reads the latest state and claims through the guarded fleet protocol. Its model/effort configuration was not reported by the scheduling API, so no particular scheduled model setting is asserted. The existing CLI publisher retains all prior handoffs.

The LTS exact-claim response returned lead role and othersWorking 0 at approximately 16:01 UTC. Its public page/brief remained cached, and the plan POST returned 403. At approximately 16:38 UTC, the exact-target board returned degraded=true, boardEnabled=false and explicitly reported a database outage. The current external lease and current external activity are therefore unconfirmed; an empty degraded board is not evidence of zero competitors. The live internal fleet claim and public issue37 coordination remain the reliable current ownership evidence.

### Multiplicative structure and the remaining gap

A second independent proof closes dense multiplicative boxes of every fixed rank, with arbitrary positive rational generators, side lengths and common scaling. It proves at least c(d,C)n supporting primes, even among primitive sums from one anchor on an appropriate dense slice. Both the construction and obstruction agents checked the full argument; see construction/multiplicative-boxes.md. Experiments/multiplicative-box-obstruction.md gives a separate shortest-vector proof for full equal-sided boxes. Freiman and multiplicative Balog–Szemerédi–Gowers imply that hypothetical little-o witnesses must also have vanishing normalized multiplicative energy.

An explicit projective-plane and Hadamard construction in obstruction/abstract-quadratic-example.md gives n of order r² in the abstract signed-laminar/CND hypotheses used by the known square-root proof. Root checked its kernel calculation independently. Therefore those abstract hypotheses alone cannot imply n=O(r log r); additional arithmetic or one-dimensional logarithmic-kernel information is essential. The abstract example supplies no integer realization with supported pair sums and is not a counterexample to the root. Current work investigates whether its combinatorial pattern can be lifted arithmetically with controlled cofactors, or whether stronger logarithmic-kernel constraints exclude it.

### Further reviewed extensions and exact-lift barriers

The translated-multiplicative-boxes.md argument extends the linear supporting-prime lower bound to every positive-density affine image of a fixed-rank positive rational multiplicative box, with arbitrary rational translation and nonzero rational scaling. The construction agent independently checked its denominator, close-pair, sign, and valuation estimates. A mixed-sign translate is handled by retaining a substantial sign class. Consequently a little-o witness sequence would have unbounded multiplicative doubling after every rational translation, uniformly in the choice of translation. This remains a handwritten, literature-unaudited supporting theorem, not a checked root solution.

The experiments agent independently developed a second additive-doubling proof using shortest scaled lattice vectors and active-coordinate fibers; the obstruction agent checked it. Its detailed argument is in experiments/additive-doubling-obstruction.md. It agrees with the earlier fixed-rank-box proof and should not be mistaken for a separate resolution of the root.

construction/projective-character-lifts.md records why two natural rational-character lifts of the abstract quadratic example introduce linearly many extra supporting primes. It also records an exact label-list incompatibility when all intergroup sums are products of a factor depending only on the two groups and a factor from one common projective-label list. The unrestricted case with edge-dependent exponents and cofactors remains open.

The next research directions are unstructured families with vanishing normalized additive and multiplicative energies, superpolynomial primitive prime-power heights, and exact arithmetic constraints that are absent from the abstract signed-family model. Refining the already excluded fixed periodic and bounded-doubling families does not solve the remaining root.
