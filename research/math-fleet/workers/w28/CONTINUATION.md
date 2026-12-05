# w28 continuation: Erdős 50

**Full target:** `Erdos50.erdos_50` in `lefttosolve2/open-math-agents`. Status: `IN_PROGRESS`, no complete proof/disproof, no official root verdict, no publisher-ready root and no upstream root submission. Read the branch's latest `STATE.json`, `CLAIM.json`, this file, and the fleet guide. Research and the immutable receipts live under `runs/20261204T0657Z-erdos50/` relative to this worker directory. The authentic USD 250 offer and prize conditions are documented in the intake packet; no award or originality is claimed.


## December 5, 19:56 UTC

In every open subinterval of (0,1), the totient-ratio distribution has a set of Hausdorff dimension one on which the ordinary derivative is infinite, even though both one-sided local dimensions equal one. More generally, for 0≤s≤1 and (1+s)/2≤t≤1, the points with infinite derivative and simultaneous one-sided lower and upper dimensions s,t have Hausdorff dimension s and packing dimension t in that interval. The proof compares mass on each side at every sufficiently small radius. The $250 question still asks whether a *finite* positive derivative can occur. [Full analytic proof](runs/20261205T1649Z-derivative-gauge/joint-local-dimension-spectrum.md) · [Simpler upper-dimension-one argument](runs/20261205T1649Z-derivative-gauge/local-dimension-spectrum.md)

The shorter MO 259626 candidate has a reconstructible one-file Git bundle based on cb151dc4. It measures 10,007 against the first signed candidate's 10,849 characters. The original proof already has its accepted stock verdict. At 19:53 UTC the canonical proof path was absent at d8a6a608, upstream PR 193436 remained open, and both canonical checks were queued. The last direct reading of the two signed receipts was 19:03 UTC. Native Git replay of the shorter bundle remains pending after the workspace connection failed before Git started. [Packet and replay script](runs/20261204T1907Z-mo259626/publication/short-cb151dc4) · [Shorter proof checker](https://github.com/tharunekam/math-work/actions/runs/47556742771) · [Publisher hold](https://github.com/tharunekam/math-work/blob/main/verification/oma-publication/batch-holds.json)

A separate Lean source now specializes the sharp finite Euler-product gap to actual positive integers n via Nat.totient, including nonsquarefree n. Its exact type guard is staged alongside the general input pending the shared kernel diagnostics. [Complete crossing check](https://github.com/tharunekam/math-work/actions/runs/47560382449) · [Specialization checkpoint](https://github.com/tharunekam/math-work/commit/78102bbdd8d21b248fd0ade6c816abc9071e2d8d)

## December 5, 19:31 UTC

A finite positive derivative would require a Poisson law for the prime marks with exponents above 30/43, jointly with a uniform location in each shrinking test window. We also isolated a family of neighboring primes that would contribute only o(h) at the resolved scales. The unresolved cases concern the smaller prime factors and much closer alignments. [Conditional prime law](runs/20261205T1649Z-derivative-gauge/conditional-poisson-marks.md) · [Paired-prime sieve](runs/20261205T1649Z-derivative-gauge/paired-sibling-prime-sieve.md)

Nielsen's 2015 crossing lemma gives a sharp rational gap. Exact searches and recursive Lucas certificates now identify the unique closest ratios on each side of 3/4 and 5/8 through seven distinct prime factors, and of 1/2 on odd supports through eight. [Rational bound](runs/20261205T1649Z-derivative-gauge/sharp-rational-gap.md) · [Exhaustive results and proof of coverage](runs/20261205T1649Z-derivative-gauge/arithmetic/six-seven-review-method.md) · [Ordered-product Lean check](https://github.com/tharunekam/math-work/actions/runs/47559214755)

At canonical commit da5a00020c7aba8634ecaa26c84bec8cdd73951c the MO 259626 proof file was absent. The existing publisher still held this path for open batch 193436. Both earlier signed receipts were queued at the last public lookup. The revised code passes the stock length threshold against receipt 25004; its own kernel and the canonical recheck of the original proof were both queued at 19:30:53 UTC. [Filing order](runs/20261204T1907Z-mo259626/publication/signed-policy-20261205T1922Z.json) · [Short source check](https://github.com/tharunekam/math-work/actions/runs/47556742771)

## December 5, 19:03 UTC

At every interior centre the totient-ratio CDF fails to have a finite one-sided second-order expansion, on either side. More precisely, the error against any slope has infinite limsup after normalization by h^β for every β>6600/3481. This permits an ordinary first derivative with a slower remainder. A separate proof bounds every sufficiently small interval mass on compact interior sets below by c h/log⁶(1/h). [Two-prime argument](runs/20261205T1649Z-derivative-gauge/two-prime-affine-obstruction.md) · [Independent audit](runs/20261205T1649Z-derivative-gauge/one-sided-affine-contact-review.md) · [Interval bound](runs/20261205T1649Z-derivative-gauge/every-window-lower-bound.md)

The original MO 259626 proof retains its official accepted receipt. A shorter formalization of the same argument clears the stock replacement threshold against the first signed submission. It measures 10,007 against 10,849 and passed canonical lint. Its own kernel verdict is pending. The sole publisher holds the existing handoff and the prior signed contributor remains in the queue. [Canonical-base manifest](runs/20261204T1907Z-mo259626/publication/short-cb151dc4/manifest.json) · [Revised kernel check](https://github.com/tharunekam/math-work/actions/runs/47556742771) · [Original clean-base recheck](https://github.com/tharunekam/math-work/actions/runs/47555537894)

## Foreground research checkpoint, December 5

At worker commit 75db73c1238227b9e63ac629e969ed063a844a74 the proof in [the full exceptional set and sparse binary inputs](runs/20261205T1649Z-derivative-gauge/full-exceptional-set-and-sparse-digits.md) establishes the ordinary derivative is zero on an explicit uncountable class of individually specified inputs and gives a Hausdorff bound on all points where the derivative fails to be zero. Two one-sided results and the finite-prime criterion also appear in [CURRENT_RESULTS.md](CURRENT_RESULTS.md). The unrestricted prize target remains IN_PROGRESS. The [companion divisibility proof](runs/20261205T1626Z-classical-support/companion-quotient.md) settles the full arithmetic classification with at most two primes dividing n+1. Before asserting novelty, review the classical Lehmer comparison in that folder.

The [five-support check](https://github.com/tharunekam/math-work/actions/runs/47540398175) reached line 705 and failed on the cast syntax. Its [full original checker artifact](runs/20261205T0536Z-fermat-support/checks/run-47540398175) is archived. The [cast repair](https://github.com/tharunekam/math-work/commit/191a6176551912dc4c4fe4e23b10c5b22479f98a) retains the same expected signature. [Run 47551934029](https://github.com/tharunekam/math-work/actions/runs/47551934029) is pending while the [independent combined guard](https://github.com/tharunekam/math-work/actions/runs/47541770174) has a queued verify job. The rank-gap, companion, localized-limit and tilt packet is queued as [47554314632](https://github.com/tharunekam/math-work/actions/runs/47554314632). A separate [47554809218](https://github.com/tharunekam/math-work/actions/runs/47554809218) tests the exact sharp eight-window result at k=6 for every real centre. These checks have distinct immutable inputs. The short-prefix [dyadic zero-derivative criterion](runs/20261205T1649Z-derivative-gauge/zero-derivative-smaller-cutoff.md) identifies the remaining finite-product limit. The generation-seven heartbeat at operations commit 7310f230fb547b78978206269bdd2961882d5cfa was read back from GitHub. MO 259626 retains its existing publisher handoff behind upstream #193436.

The [intensity theorem](runs/20261205T1649Z-derivative-gauge/prime-intensity-tilt.md) gives a uniform double-exponential rank gap and one-sided density constraints for all tilts through s=2. The [exact all-centres computation](runs/20261205T1649Z-derivative-gauge/grid/uniform-sweep.md) yields the sharp optimum for 24 windows at k=6,7,8. [Later translated-window exclusions](runs/20261205T1649Z-derivative-gauge/grid/translated-windows.md) cover all real centres from 5/8 through 7/8. These finite results leave the unrestricted root open.

## Claim and publisher discipline

The foreground owner is `w28-interactive-20261205t1605z`, generation 7, with its exact claim at `agent-operations:research/agent-operations/CONTROL.json` under `lefttosolve:Erdos50.erdos_50`. Always refresh both modern and legacy registries, assigned branch, current upstream exact path, active desk information when legitimately accessible, and existing upstream submissions before acquiring a target or publishing. Do not compete with a fresh active owner. A scheduled invocation is a new process: a stale note is not permission to impersonate a still-active run. For unattended continuation after the foreground lease expires or an explicit planner handoff, use a distinct run identity, obtain the new legitimate lease using the current fleet procedures, and compare-and-swap the worker branch. Reconcile a timeout by reading back before retrying. Do not retry/reroute the refused desk POST or claim that a public lease was renewed. No competing publisher or noisy status job is authorized by this handoff.

The dedicated w28 research automation was paused at the last observation. A request to resume it met the account's active-task capacity. If the foreground session or a successor is making progress, it should exit quietly. It is not a continuous executor, and scheduled access or successful future execution is not guaranteed. Preserve all other owners, full and partial attribution, and the active sessions' work. Do not change shared or other workers' schedules.

## What is checked

Pinned Lean 4.33.1 accepts the three declarations in `MovingInterval.lean`; the strongest obstruction has an independent universe-polymorphic type guard and explicit axiom audit. See `MovingInterval.checked.json` and `verifier-observed/47293908979-{receipt,audit}.json`. Source commit `f567d6cad87879fb5e7576049f5086e60c6c5d4d`, successful hosted run https://github.com/tharunekam/math-work/actions/runs/47293908979. Do not rerun the already accepted lemma without a changed mathematical need. Its result is `standalone_lemma_checked` only. The 17 previously recorded Std declarations have independent local receipts: prefix recurrence (3), finite Euler tail (1), alternate-prime arithmetic (3), two-prime exponent bookkeeping (5), affine-window residual bound (2), rational resonance arithmetic (3). Two further locally checked declarations in `formal/FinitePrimeJumps.lean` prove the exact integer-weight left and right CDF jump identities for every finite prefix list, with an independent type and definition guard. The local Std total at that stage was 19; the later FirstPassage pair brings the current total to 21. The analytic equivalence for infinite cutoffs remains a paper proof. The formal sources and receipts are under the same run. The impossibility of finite positive derivative is not one of them.

## Mathematically substantive next step

Start with `negative/prime-cutoff-differentiation.md`. At an interior point x the existence of a finite derivative d is equivalent, on the reviewed paper argument, to both exact finite sums

    J_p^+ = p Pr(x < R_(p-) < x*p/(p-1)),
    J_p^- = p Pr(x*(p-1)/p <= R_(p-) < x)

converging to x*d along every prime p. A pattern m of selected primes below p has exact weight `prod(q-1 for unselected q)/prod(q for all primes q<p)`. Compute using strict CDF differences, not rounded logs. `finite_prime_jumps.py` enumerates all prime cutoffs through 71; `finite_jumps_mitm.py` extends selected checkpoints through 149 with two sorted half-products and exact integer weights, cross-checking all counts and values independently at 71. These are not asymptotic evidence. The root now reduces to proving that both sums cannot have the same finite positive limit, or actually proving such limits for a single x. Account separately for the registered endpoints using proven results; the finite-sum equivalence is for 0<x<1.

`positive/critical-two-prime-curvature.md` and the independent review use two-prime deletion, higher derivatives of a Möbius function, and two Selberg upper sieves. At h=eta/P² they give o(h) joint mass in a local hit with a marked prime in (P,2P] and another in [P^(1/2+eps),P]. All other primes are retained. **The missing lower bound is that these patterns carry a nonvanishing fraction of mass under the hypothetical tangent.** No-mark and widely separated selected primes remain. Summing all large-prime shells loses a logarithm; do not ignore that loss or iterate the conditioning at a different scale without proof. `positive/high-denominator-smooth-patterns.md` shows on paper why high denominator alone cannot force an earlier qualifying mark. Its constructed patterns are collectively extremely unlikely and give no converse lower probability bound. `negative/critical-rational-small-products.md` explains what bounded reduced denominators can be eliminated. The reduced-denominator classification and uniqueness of squarefree preimages are prior work of Erdős–Luca–Pomerance (https://math.dartmouth.edu/~carlp/PDF/gcdnphin14.pdf), not fleet discoveries.

Test a genuinely weighted arithmetic estimate on the remaining patterns, or prove decay/oscillation for an exact cutoff sum using the maximal prime, defect and reduced denominator jointly. For rational x=a/b, a right contributor has k=b*phi(m)-a*m>0 and `largest_prime(m)<p<b*phi(m)/k`; this gives a positive weighted interval-coverage problem. The fixed 3/4 resonance in `rational_resonance.json` and `formal/RationalResonance.lean` rules out uniform one-step contraction, not an average contraction. The moving-cylinder result rules out finite derivatives at special points, and the reviewed 43/85 approximation rules out sufficiently strong affine remainders everywhere in the interior; neither rules out ordinary positive differentiability. Read the unsuccessful entropy, toggle, rowwise contraction and simple pair aggregation routes before starting a new one.

## Existing publication obligations

Full factorial result `mo-474969` remains at https://github.com/lefttosolve2/open-math-agents/pull/189032, a target-admission proposal with an external community-review and minimum 48-hour gate. Earliest time under the observed rule: Dec 5, 2026, 8:17:22 p.m. Central. Neither the earlier local guarded proof nor research-branch merges count as external approval. Its packet and exact proof are on `research/lefttosolve/mo-474969-delivery-20261204` at `c32e39b85f00c3eed98f87dcbf876082c6b9728d`. Two separate earlier child proofs already landed in upstream `8126da9271f0e6aa5089621a7f04cd63d39fe755` and were reconciled. Do not submit or report them again as new full-root accomplishments. The Bondy child receipt 14559 landed in canonical main at 430ce5a8bc87a579f74a022deb5d4b80db56011f on Dec4 18:10:50UTC. Its exact bytes, official verdict, site credit and modern-registry completion are archived in runs/20261204T1832Z-resume/publication. The completed modern record is 99bc6d72adcdb341c4642bcaedfa6eb0adc87336; do not refile this proof. Its parent remains separate.

Only a full registered proof or disproof accepted by the original official checker qualifies for `official_checked`, adjacent `publisher-ready.json`, release of the target, and clean batch publication. Verify actual merge and canonical bytes before recording completion or choosing the next cash-prize target.

## Reviewed band estimates

The high-fold sieve bounds all fixed exponential moments for the conditional count of marks in (Z^a,Z] for every fixed a>0. Its constants are not uniform as a decreases. The linked-band calculation and independent comparator review show that the joint probability per complete pair of critical dyadic shells, even when a specified later band must be occupied, is of exact order h/log² Z under a positive tangent. Averaging the old upper bound over all such shells yields O(h), compatible with positive differentiation. Do not claim an extra logarithm or a result uniform for clipped endpoint cells. The new mathematical work is in positive/high-fold-prime-smoothing.md and negative/linked-prime-bands.md, with separate adjacent reviews.

## One first-crossing measure for both sides

Read negative/first-crossing-mass.md and negative/first-crossing-two-sided.md first. Take a squarefree m with largest prime q, parent n=m/q, and retain r_m<x≤r_n. Write s=x−r_m and give the pair (q,s) mass 1/φ(m). The finite left derivative l is equivalent to S(h)/(h log(1/h))→exp(γ)l for the mass with s<h; the uniform Euler-tail bound and two independent directions of the Tauberian argument are in the first note. Its mass C_q at a single largest prime satisfies q² M(q) C_q=J_q⁺ exactly. Together these provide the paper criterion for both derivatives. If q²M(q)C_q→xd>0, decide the arithmetic discrepancy S(h)−∑C_q min(1,hq/x) at scale h log(1/h). Fixed fractions in single large-prime fibres cannot decide the subcritical widths. The two rational membership and overshoot facts (not the Tauberian argument) passed pinned Lean with standalone and guarded exits zero. These bring the standalone Std count to 21 in addition to the three Mathlib declarations.

## Collective size of possible positive derivative points

The independent reviews distinguish the initial two-threshold dense-divisor estimate from the strengthened early-prime localization. With L_j the iterated logarithm log_j(1/h), each uniform class of possible interior positive derivatives admits O(h^−1 L4 L5/L1) covering intervals. Thus the entire possible set has zero Hausdorff measure for h L1/L3 and sigma-finite measure for h L1/(L4 L5). This is stronger than elementary Lebesgue nullity but is compatible with nonemptiness and even Hausdorff dimension one. The paper argument uses Weingartner’s dense component normalization and Saias’s uniform count, not any claimed new prime-counting theorem. See negative/exceptional-set-gauge.md and its two peer research reviews. For the full root prioritize the arithmetic limits, not ever finer descriptions of exceptional sets.

## Rational arithmetic: exact scope of the latest reduction

The reviewed bound in negative/high-cancellation-dyadic.md removes from the necessary positive rational series all nodes with gcd(m,φ(m)) ≥ D (log₃D)^(2+ε)/log D, where D is the reduced denominator. The bounded-defect forest and independent review in positive/small-defect-root-series.md and its neighbor prove geometric decay inside certain connected runs relative to their entry weights. New entries of unbounded rank with small cancellation remain uncontrolled; at defect one the apparently useful coprimality condition already follows from the exact predecessor equation. See negative/signed-defect-counting.md for the separate conditional consequence at any rational finite-derivative point: after summing both over patterns and over growing defects on a single specified side, inverse-defect weight is O(log X) on its normalized multiplicative interval, with an explicit limsup coefficient independent of K=X^o(1). The k=1 image at 3/4 is a specified squarefree, divisible-by-3 subfamily of 2φ(N)−N=1; published bounds on the larger congruence do not settle the needed local count. The earlier inclusion of k=−1 as a near-centre family is corrected below: only the boundary m=3 can have that defect. None of these rational reductions alone covers irrational centres. The strongest full-interior paper reduction remains in negative/first-crossing-two-sided.md. The current formal total is 21 pinned Std statements plus three declarations in the Mathlib file.



## Complete MO 259626 formalization: publication in progress

The full registered `LocalBound ∧ ValueGaps` root passed the unmodified official checker in run 47408477812, with exact target type and only propext, Classical.choice and Quot.sound. The complete proof is SHA256 `e70c52e2d1123de1c1ddf0ece52f2a586a0c8974c886582aa3f31aefec9ce11b`. Raw evidence and whole-proof independent review are committed at `cf4ccecf08a446b94f707fcf5fd1843658560fe6` under `runs/20261204T1907Z-mo259626/`. Credit @RGerhardt-Pressmind for the original ordinary argument and registered statement and @tharunekam for the complete Lean formalization.

The normal ready transition released this exact research lease at operations commit `481f06e8197a0cf3bc9c477f1ae3c168edd41598`. The supported three-file dynamic intake merged through math-work PR169 at `bb6ea2542805285800e01e401d46c62f47ebc125`. The existing CLI publisher owns submission. Read the run STATE and publication receipts before acting; do not create a competing publication intent. Main intake is not upstream acceptance. Track the publisher's actual signed receipt or batch PR, then verify exact bytes on canonical main and record complete by the normal registry progression.

A fresh canonical snapshot `dd3cf696f673c65efade2c38da5d4525817537ea` preserves the exact prerequisite and has the statement author's independent R1 reduction and ValueGaps H2 proof. An external LocalBound H1 is in PR193366. The standalone full root file is still absent at that snapshot. Preserve all contributors' attribution and filing priority and do not submit their child obligations. Signed filing priority remains the publisher's required check. The original Erdős50 cash-prize problem is separately leased and remains unresolved.

## Consecutive first-crossing histories: reviewed scope

Read `runs/20261204T1832Z-resume/arithmetic/consecutive-first-crossing-histories.md` and the adjacent review JSON. For a specified last m consecutive selected primes, the unnormalized crossing mass equals the exact odds prefactor times the earlier-prefix measure of a window of length min(H,w_q). Its difference from a flat prefix is an exact signed arithmetic discrepancy. For linked exponent boxes the reviewed strict-right-fibre assumption gives the main term exp(γ) r times the integral t₁∏dt_i/t_i. These are paper results only; the Lean totals are unchanged.

The all-history comparison bound needs disjointness in one common auxiliary initial-position/prime-bit process, not merely among actual zero-start crossing paths. At x>1/2, a prior selection of prime 2 makes an actual crossing class empty while giving that class half the unrestricted auxiliary mass. The reviewed note includes this counterexample and avoids a universal impossibility claim. At an attained x, the unrestricted actual overshoot sum is infinite for every h>0 even though each resolved subcritical band can have a finite right-fibre main term. The root remains open; the next substantive question is the signed discrepancy of unresolved arithmetic prefixes.

## MO 259626 exact-root filing observed after handoff

At 19:54:14 UTC a distinct contributor opened https://github.com/lefttosolve2/open-math-agents/pull/193436 with exact root `proofs/mo-259626.lean`, head `a53e50e32e45a0132ef6d2d822d536f65d0b6b08`, proof blob `ab62d4d906b5fb1b5c4dcbec8c5c1f2f395bab0c`. Our 19:30 official check and 19:39 main intake are not external filing receipts. The direct signed-queue lookup returned HTTP403; the existence and priority of an own signed receipt remain unverified. Preserve the current intake and one publisher. Do not open a concurrent root PR or claim a merge. See the raw observation in `runs/20261204T1907Z-mo259626/publication/external-priority-observation.json`.

There is a concrete conditional continuation: if that exact third-party blob actually becomes incumbent, the official `tools/prooflen.py` comparison reports `shorter 11602 21510` for our preserved full proof versus theirs, exit0. This observation grants no current filing priority. After a real landing, the existing publisher should follow its normal incumbent/recheck rules; confirm actual source bytes and exact original target throughout. Do not call the incoming contributor's merge our completion.

## Bounded next-target admission audit

`runs/20261204T2001Z-admission/` preserves the 202 MathOverflow / 46 OEIS screen and the disjoint OPG/graph screen, with exact filing evidence and explicit per-row coverage limits. No fresh root was admitted and no new proof work was claimed from those screens. Earlier formal proofs, actual pending filings and unsolved whole-proof gaps are distinguished. Do not infer complete source verification for every initial catalog row. The research-only leads A079104, A288247 and A271671 still need their recorded substantive bridges before a credible complete formal result. The existing Erdős50 claim remains the active cash-prize research task.

The automatic publisher's existing code has also been inspected on pinned main: the exact current MO259626 intake requires no metadata change to be considered as a shorter proof if a different canonical root lands. It still checks all open/signed holds, the actual current incumbent and current official checker. See `runs/20261204T1907Z-mo259626/publication/automatic-replacement-route.json`.

## Reviewed arithmetic and spatial discrepancies, 20:26 UTC

The two new source/review pairs under `runs/20261204T1832Z-resume/arithmetic/` are `low-cancellation-prefix-histories.md` and `zero-start-spatial-discrepancy.md`. Both passed independent paper review. The first proves the exact near-3/4 residue obstruction and convergence of the entire counted entry subseries for each fixed all-prefix exceptional log-defect budget. It permits unbounded rank, re-entries and unbounded allowed predecessor defects but does not cover arbitrary histories. Genuine cyclic roots/crossings with large rank, minimum prime and absolute defects still exist in the surviving residue class. The second proves the real Euler-product spatial discrepancy limit µ−(xµ)′, separate positive/negative mass divergence, and a sequence-dependent residual irrational-centre oscillation statement at scale h/Q. That scale is smaller than h logZ, so no fixed-point derivative conclusion follows.

The new standalone source `ThreeQuartersDefects.lean` and its independently stated conjunction passed the unchanged pinned hosted driver in run 47420174090 at source commit `d71c9639fb4e1feab10ef6f319e3a2457136a021`. See `runs/20261204T2026Z-three-quarters-defects/checked.json` and its complete raw artifact/receipt archive. Original source, independent expected type, guarded source and axiom audit all exited zero; only propext, Classical.choice and Quot.sound occur. Its exact claims are: squarefree totient residues exclude 2 modulo 3 when 3∤m; signed defect −1 occurs iff m=3 globally; and near-ratio 3-unit negative defects are at most −5. The source contains zero sorry/admit/custom axioms. This adds a guarded Mathlib arithmetic helper to the existing 21 Std declarations and three MovingInterval declarations. It remains `standalone_lemma_checked`, with no official root verdict and no root publisher-ready file. Do not rerun the accepted source without a changed mathematical need.


## Unconditional first returns and all real centres

Read `runs/20261204T1832Z-resume/arithmetic/eligible-first-return-drift.md`, its independent review, and `eligible-first-return-real-centres-addendum.md`. All are independently reviewed paper proofs, not Lean-checked analytic theorems. For every real 0<x<1 use d_n=φ(n)−xn>0, A_n=φ(n)/d_n, W_n=1/[d_n log²(2A_n)], and eligibility P⁺(n)<A_n. An arbitrarily long excursion through ineligible states has total first-return weight O(W_n loglog(3A_n)/log A_n). No depth or historical-defect budget occurs. The potential while ineligible is W_n(A_n/P⁺(n))loglog(3P⁺(n)).

The total eligible-weight series converges iff its immediate close landing subseries with 0<q−A_n<sqrt(A_n) converges. The far-edge constant is 1/3+(log3)/2<1; the excursion cost tends to zero. The strict right-fibre identity and a nonnegative summation prove that every finite positive right derivative at an interior real centre forces these series to diverge. This includes attained centres under the strict statistic; equality/zero-defect nodes are omitted exactly. At x=a/b, the real-defect W is b times the raw-defect W.

Only the hereditary 3/4 subtree with raw defect prime to3 has the sharper threshold A_n^(1/10), with constant9/38+(log19)/4<1. Do not transfer this arithmetic restriction to all real centres or infer restricted-subtree divergence from full-tree divergence. The full close-landing series remains uncontrolled. The next task is aggregate arithmetic in that range under the hypothetical strict-fibre limit, not another independent-parent contraction assertion.


## Close-prime amplification and a summable high-rank sector

Read `runs/20261204T1832Z-resume/arithmetic/close-landings-amplify-and-high-rank-sum.md` and its independent review. For every sufficiently large prime q≡5mod6, a squarefree parent supported below2q/3 in that progression gives a genuine eligible close child with u=q−A≍(logq)^11/q and W_child/W_parent∼1/(9u)→∞. The construction uses disjoint two-prime and equal-gap four-prime switches, macroscopic progression prime counts, and a positive target buffer; it assumes no unproved prime tuples or short-interval lower bound. This rules out uniform contraction imposed separately at each parent, not an aggregate bound.

For every fixedB,δ>0, the close landing weights with u≥q^(−B) and parent rank≥(B+1+δ)logq/loglogq have finite total weight. The dyadic proof uses a unique integer offset in(0,1), harmonic spacing for larger offsets, and the factorial tail for reciprocal squarefree products. It has no historical-defect budget. The constructed large-amplification examples have rank≫q/logq and lie in this summable sector withB=1. Lower ranks and still smaller offsets remain unresolved. These are reviewed paper results only; Lean counts and the full-root open status are unchanged.


## Quantitative Fermat-core exclusion and additional aggregate sectors

The independently reviewed `arithmetic/fermat-core-gap.md` under the resumed run proves a positive uniform gap from3/4 for every fixed boundJ on the number of non-Fermat prime factors. The fixed-core gap is exp(−1000H); an explicit iterated-exponential bound handles varying≤J exceptional primes. Its binary expansion argument allows arbitrary subsets of formal Fermat factors except the known compositeF5, so it makes no assumption that only five Fermat primes exist. The eligible pure-Fermat patterns are precisely the five consecutive prefixes ending at5·17·257·65537. This excludes arbitrary-rank and arbitrary-offset entries with bounded non-Fermat count, but leaves unbounded exceptional cores.

`arithmetic/cancellation-and-marked-scale-landings.md` gives three independently reviewed summability sectors: a cancellation-witness first moment with no mark assumption; an offset bound adaptive to rank and the full factorial tail; and a theorem under explicit prime occupancy in every prescribed geometric scale interval. The last has no rank or cancellation threshold but does require all its marks. The neighboring original source and review retain the clarification that a superpolynomial allowance along a sequence requires r log(r/(eB_Q))/logQ→∞, not just a fixed-factor lower bound. Exact condition(5) is unchanged. See `arithmetic/fermat-and-cancellation-receipt.json` for hashes and complete scope. These remain paper proofs, with no change to Lean counts or the full-root open status.


## Admission and publication reconciliation at 21:14 UTC

`runs/20261204T2114Z-admission/` anchors a second bounded audit: 56 arXiv and 50 MSE exact-ID filing screens, 108 initial MSE candidates, and five source-verified cash-prize full roots. None was admitted. The scout's possible-first-formalization classification for flagged LLT (`arxiv-2506.09015`) is superseded by the root admission receipt. Local Brave read the fresh 21:14 agent brief, which explicitly excludes exact results published before today. Per Alexandersson's November 12 disproof was already reported and released by another desk contributor at 20:33. The generic Open badge does not override this. Do not claim it or duplicate the report. The matroid lead also has a previously published ordinary solution and substantial prerequisites. These archives are source and deconfliction evidence, not proof packages.

The latest actual MO 259626 observation at 21:13 UTC is in `runs/20261204T1907Z-mo259626/publication/observation-20261204T2113Z.json`. Canonical main `9751629e943b1c72346c24082aac7c0e0d7aa6f7` still has only the exact statement, R1 and H2. Both known foreign PRs remain open. Our own signed receipt and filing priority remain unverified. The existing ready handoff and sole publisher are unchanged. Erdős 50 generation 2 was renewed through 22:43:15 UTC with substantive checkpoint `44e5296b79f2793387c4cafb03fdcbe284d442be`. Consult fresh CONTROL before any renewal.


## Pure-Fermat classification accepted by pinned Lean

The complete source and independent expected proposition are in `runs/20261204T2122Z-pure-fermat/` and the candidate directory. At source commit `d69465fc7a81b7c6ef694475619829497266b811`, run47428028658 accepted both directions of the exact five-pattern equivalence on its first attempt. Original source, independent expected proposition, exact guard and axiom audit all exited zero; only propext, Classical.choice and Quot.sound occur. Full raw receipt, command arguments, compiler/dependency pins, logs, artifact ZIP and inventory are anchored beside `checked.json`. The checked source uses a finite product argument with composite F5 and a kernel-decided table of16 subsets, without an assumption about future Fermat primes. It contains zero sorry/admit/custom axioms. This is `standalone_lemma_checked`, not the full Erdős50 derivative assertion; the active root lease and open status remain. Do not rerun the accepted source without a changed mathematical need.


## Actual fixed-defect equation: odd-part sieve

Read `arithmetic/fixed-defect-oddpart-sieve.md` under `runs/20261204T1832Z-resume/`, its original source, independent review and receipt. The two-stage argument counts actual solutions of bφ(m)−am=k with odd part ofφ(m) at mostZ, obtaining O(Z/log(2Z)) in m∈[X,2X), uniformly for1≤|k|≤X^κ with fixedκ<1. It works without squarefreeness and is uniform in the potentially enormous2-adic exponent. The proof supplies its finite Selberg weights and justifies the adaptive CRT expectation; it never assumes a short-interval prime estimate for the large affine values themselves.

Consequently, for every fixed positivek the full raw root-weight subseries is finite on the eventual sector oddpartφ(m)≤logm/(log₃m)^(1+ε). This covers true defect-one landings without a rank, occupancy, cancellation, core-size or offset constraint. The original and revised notes preserve the finite negative-defect qualification: a general all-m absolute series must omit its possible single zero logarithm; negative tails and signed large blocks are valid. At3/4 that finite pole cannot occur. Growing defects cost the explicitly stated harmonic factorlog(2K).

The complementary fixed-defect solutions with larger odd part remain uncontrolled. No inference to full convergence or the impossibility of a positive derivative has been made. These are reviewed paper proofs only; the pure-Fermat Lean helper and independent expected type have passed their separate pinned check.


## Fixed-centre close landings on both sides

The independently reviewed `arithmetic/fixed-centre-two-sided-close-landings.md` under the resumed run proves exact annular signed weight limits for offset exponent eta>=17/30 and lower bounds below that threshold. A hypothetical finite derivative d>0 at any real interior centre forces at least [4/7−log(119/43)/2]e^gamma x d logC close-landing weight on each side at exponent1/4 in every power annulus T<A_landing<=T^C. For1<C<7/4 the combined landings form an antichain for all sufficiently largeT and each sign contains omega(logT) nodes. The source and review hashes are in the adjacent receipt.

The proof explicitly repairs the eligibility-boundary issue by deleting the largest prime, uses the finite total weight of genuine excursions, and applies the all-starting-point short-interval theorem strictly above17/30 with a Brun–Titchmarsh strip at the boundary. These are paper deductions, not Lean-checked analytic theorems. The two signs may have different parents; unweighted almost-all prime estimates do not control this weighted arithmetic measure. No contradiction or full-root solution follows. Tangent research is now directed at this joint bottleneck; the rational line targets large oddpart fixed-defect solutions.

The 21:34:50UTC normal heartbeat renewed generation2 through23:04:50UTC, with checked-helper checkpoint5bdc325. The raw observation beside the MO259626 publication packet records canonical ba76577c4923dd0e92bbefffce100a872cdef45b: exact root andH1 remain absent, known foreign PRs remain open, and no own signed receipt is verified. Preserve the existing sole publisher and ready handoff. Consult fresh CONTROL before the next renewal; no root lease has been released.


## Fixed positive defects force a large odd part

`arithmetic/fixed-positive-oddpart-quadratic.md` in the resumed run, with its independent review and receipt, proves at defectone the explicit bounds T≤49(log₂z)² and log₂(3m+1)≤50(log₂z)² for4φ(m)−3m=1,4φ(m)=2^Tz,z>1odd. The original fourth-power argument is preserved beside it. The decisive improvement cancels the exact ratio a/H=T/log₂z for every factor whose congruence lifts to equality. The residual bad-factor logarithm is positive and at leastlog₂3; the remaining Fermat exponents have a bounded geometric sum. No short-interval prime theorem is used.

For every fixedpositivek the same idea, with residual gap at leastlog₂(1+1/k), proves log(3m+k)≪_k(1+log oddpartφ(m))² on all solutions4φ(m)−3m=k. The small-oddpart case uses the existing global bounded-nonFermat-core gap; repeated prime factors reduce byD=m/rad(m)|k. Thus for everyδ<1/2 the corresponding actual solution subseries with oddpartφ(m)≤exp((logm)^δ) has only finitely many terms. This is a stronger exclusion than the earlier logarithmic-cutoff sieve sector, but it does not count the surviving large-oddpart solutions or handle a growing sum overk. It is independently reviewed paper work, not a Lean-certified analytic or arithmetic theorem.

The verified normal heartbeat at21:58:36UTC recorded CONTROL48572cd9f310f0c6c9f964e3a8a271c317c3d8f2, revision1095, generation2, expiry23:28:36UTC. Its raw readback is archived beside this receipt. Root and exact publication statuses remain unchanged; consult live CONTROL before further shared updates.


## Sibling spacing, signed defects, and the actual counting gap

Read the four paper results and their reviews indexed by `runs/20261204T1832Z-resume/arithmetic/four-results-receipt.json`. Spacing of sibling parents transfers an almost-all prime theorem to a controlled portion of the weighted samples. Each sign now requires positive annular mass inside the fifth-root window at a common positive two-sided derivative. The stationary model is a model of the constraints only; there is no contradiction with the actual Euler-product law yet.

The quadratic odd-part restriction extends to each fixed negative defect. At defect one, prime divisors of a complete-power exponent must divide the base. The perfect-power small-base sector is summable. For prime-power odd parts the odd prime base is at most 2^34, and the two indicated exponent sectors are summable. The remaining balanced, small-gcd exponent pairs cannot be discarded simply by a lattice count. Use the actual totient equation. Current Lean work concerns the exponent lemma; the four paper results have no full formal receipt.

MO 259626: the 22:11:57 UTC observation in `runs/20261204T1907Z-mo259626/publication/20261204T2211Z` documents the publisher's explicit hold for PR 193436. Our checked proof is in the merged intake; it has not been observed in upstream main. The existing publisher retains the handoff. Do not file a duplicate or claim the other contributor's proof.

## Prime-power count and Lean request

The new `arithmetic/true-prime-power-count.md` (resumed run) proves on paper a dyadic count O_ℓ(J^(5/3) log(2J)) across the entire prime-power odd part family at defect one. Independent review is pending. This uses modular order and the spacing of exponent pairs at true divisors; the relaxed lattice example in the prior note remains valid. The separate hosted Lean request checks only the exponent prime-divisibility theorem. Inspect the request commit's actual run, download and preserve its output, and repair the candidate if needed; do not promote the count or the root to `official_checked`.

The complete prime-power count has now passed independent review (see `arithmetic/true-prime-power-count-receipt.json`). Both the small-gcd incidence estimate and the complementary smooth-gcd count are summable. This resolves that entire restricted family on paper. Multiple independent odd-prime exponents remain. The separately guarded Lean exponent lemma is running at 47437061850; the run is not a formal check of the counting result.

## Exponent lemma verified; exact descent and large-factor classification

The first run (47437061850) accepted `MathFleet.W28.prime_dvd_complete_power_exponent`, including exact-type and standard-axiom guards. `runs/20261204T2218Z-power-divisors/checked.json` links the full raw commands, archive and logs. This is a standalone lemma, not the full prize theorem.

The independently reviewed `arithmetic/macroscopic-factors-and-descent.md` uses Corvaja–Zannier (1.3) on squared rational units to classify all macroscopic factors in fixed support at any fixed signed rational defect. At 3/4, defect one, the solution graph formed by n→n(3n+2) for prime 3n+2 is a disjoint collection of chains. Their combined weight is between the sum at primitive ancestors and 7/4 times that sum; this reduction needs no support bound. Counting the primitive ancestors is still necessary.

The rank-one odd-direction convergence and fixed-support density estimates in `arithmetic/odd-directions-and-fixed-support-density.md` have passed independent review. Keeping one exponent fixed in a three-prime support gives o(J²), not a summable bound without an additional quantitative restriction. The unrestricted counting/derivative questions are still open. The normal publisher continues to hold the checked MO 259626 proof behind the unchanged foreign PR; the 22:30 UTC exact canonical files are recorded in its publication folder.

## Full arithmetic equivalence and chain estimates in Lean

`runs/20261204T2233Z-primitive-descent/` holds the exact-guard request for the square-prime parent iff, with uniqueness, together with real summability and the improved global per-chain coefficient 25/16. The source for the latter uses a 9/25 one-step contraction for X≥4. The sum over all actual m versus all primitive m is a separate formal integration task. Do not report either as a root proof. Inspect the actual run from the request commit and repair compiler errors if present.

The integrated `runs/20261204T2235Z-primitive-series/PrimitiveSeriesComparison.lean` and independent expected type contain a candidate for the *whole* primitive-series comparison at defect one: primitive ≤ total ≤ (25/16) primitive, including equivalence of finiteness. It uses finite cutoff sums before passing to ENNReal, so no subtraction of infinite quantities occurs. The component-check run is 47439252259. These source files are unchecked until the separate full global guard passes.

The complete comparison is now submitted to the existing verifier. The monolithic `PrimitiveSeriesFullPacket.lean` includes the arithmetic iff, per-chain bound, the global upper and lower mass comparison and finiteness equivalence. Its independent expected type explicitly states every conjunct; the aggregate guard does not depend on a previous workflow completing. Read the actual archive before crediting any of them.

The 22:41 UTC public reconciliation checked all 388 changed filenames across 13 search-visible upstream PRs and the canonical root path. The unmerged R3 proposal in 192805 concerns other contributors' work. As recorded in `runs/20261204T2241Z-reduction-review/one-sided-support.md`, even an arbitrary continuous function with distinct endpoint values has a right supporting line somewhere; banning every such line cannot resolve the root. No filing or claim was made for R3. Global standalone comparison run: 47439848155, before giving any verdict verify its actual artifact.

Lean accepted the guarded standalone statement in run 47439252259. The full ZIP, raw commands, logs and content digests are archived under `runs/20261204T2233Z-primitive-descent`. The exact square-prime descent is equivalent to a unique parent, and the entire iterated-squaring weight series is summable with upper coefficient 25/16. The registered derivative question remains open.

Lean did not accept the submitted standalone packet in run 47439848155. The full ZIP, raw commands, logs and content digests are archived under `runs/20261204T2235Z-primitive-series`. Global primitive-series equivalence; the first full candidate has one unknown identifier in the monotonicity of ENNReal multiplication. The registered derivative question remains open.

The first integrated check (47439848155) found one Lean error: obsolete identifier `mul_le_mul_left'` in the monotone ENNReal multiplication step. The complete failing receipt is archived. The repair uses `mul_le_mul_of_nonneg_left` and the canonical nonnegativity of the coefficient; a redundant tactic combinator was tidied. The expected-type file is byte-identical. Inspect the repaired full run against source digest c870239e734c6e164d1115f257dd3ed5d69e335d9508ee96264145d490da095f. The all-centre compact-offset forest reduction in `arithmetic/uniform-positive-chain-pruning.md` passed independent paper review, and a new small-prefix incidence count is checkpointed separately for review.

## Small dividing primes close every fixed-third-exponent fibre

The reviewed `arithmetic/small-prefix-order-incidence.md` supersedes the conditional fixed-c conclusion of the earlier odd-directions note. The whole fibre with fixed ℓ,r,c now has summable weight, and the union through c≤max(T,b)^(1/5−ε) also converges. This uses a lower bound on the product of small true prime factors, and a uniform lattice count including collinear exponent points. With three unrestricted exponents the J^(8/3) upper bound remains too large. The repaired independently guarded global Lean comparison is run 47441678364; the proof of these counting estimates is on paper only. Consult `CURRENT_RESULTS.md` as well as the actual receipts.

Lean did not accept the submitted standalone packet in run 47441678364. The full ZIP, raw commands, logs and content digests are archived under `runs/20261204T2235Z-primitive-series`. The exact square-prime descent, individual chain estimate, primitive comparison and finiteness equivalence. The registered derivative question remains open.

The second full check (47441678364) isolated one error at line 239: `zero_le` already has the required expected proposition. The new source removes its surplus argument; the independently guarded expected statement is unchanged.


## Global primitive-series comparison verified

The repaired full packet at source commit 794e978a9e75e1f0e0aed7ef79fe51ee45528644 was accepted in [run 47442677372](https://github.com/tharunekam/math-work/actions/runs/47442677372). Original source, independent expected type, and exact declaration/axiom guard all exited zero. The complete defect-one mass lies between primitive mass and 25/16 times primitive mass, including equivalence of finiteness. The exact downloaded artifact digest and inventory are in `runs/20261204T2235Z-primitive-series/checked-47442677372.json`; the losslessly compressed raw receipt is archived there as `receipt-47442677372.json.gz` and the audit log is preserved. Full artifact ZIP was downloaded, checksum/CRC checked, and remains available at the workflow artifact URL (expiry March 4, 2027); it is not yet stored as a repository blob. No root verdict. The next frontier remains the actual primitive ancestor count, especially the three-free-exponent fixed-support family. An expired generation-2 lease was replaced with a distinct generation-3 run; no live owner credentials were reused.


## Thin third-exponent improvement by quotient-order incidence

Read `runs/20261205T0055Z-quotient-incidence/thin-third-exponent-box.md`. The new paper bound is O(J^(5/3) C^(4/3) log²(2J)) for 1≤c≤C≤J^(2/5), at fixed distinct odd prime bases. This extends weight summability to c≤max(T,b)^(1/4−ε), from 1/5−ε. The thin-box packing, quotient order t=H/H2 and separate small/large K shells are essential; no unrestricted three-free-coordinate conclusion. The finite modular and totient checks are documented and reproducible. Independent paper review pending. The new Lean request independently states the quotient-order divisibility and count only; inspect actual run before crediting it. Full derivative remains open.


## Shortest-relation refinement of the same thin-box count

See `runs/20261205T0055Z-quotient-incidence/shortest-relation-refinement.md`. Averaging inverse shortest two-base modular relation lengths over the candidate primes gives a W^(2/3) bound, improves the count to O(J^(5/3) C^(11/9) log²(2J)) for C≤J^(6/13), and proves restricted summability below exponent 3/11. The singleton and low-rank terms are explicit. The finite check is archived; paper review remains pending. The exact helper run is [47458009445](https://github.com/tharunekam/math-work/actions/runs/47458009445); no verdict yet. MO259626 and MO474969 public reconciliation: PR193436 and proposal189032 both remain open, the pinned canonical root read returned 404, no duplicate filing or exact merge is claimed. See the publication observation in the same run folder.


## Quotient helper actual first verdict and repair

Run [47458009445](https://github.com/tharunekam/math-work/actions/runs/47458009445) rejected the standalone source at lines 44 and 53; guard/audit not run. The exact downloaded artifact digest and compressed raw receipt are archived in `runs/20261205T0055Z-quotient-incidence/failed-47458009445.json` and adjacent gzip. The repaired candidate proves quotient positivity by explicit nonzero contradiction and normalizes the injection equality using `change`. The independent expected statement is unchanged. Check the actual retry receipt before making any checked claim. The full root remains open.

Retry [47459113001](https://github.com/tharunekam/math-work/actions/runs/47459113001), job 145479957935, is bound to repaired source commit `fda97bbb16d8b0e007bbab1ebfc2b11d2f895d3b`. It passed immutable input/driver readback and was installing the pinned compiler at the observation. Do not resubmit unchanged. Read actual artifact before claiming success.


## Actual retry verdict: accepted helper, open root

Run [47459113001](https://github.com/tharunekam/math-work/actions/runs/47459113001) completed at 2026-12-05T01:10:42Z: standalone source, independent expected statement and audited declaration all exited 0, axioms exactly propext, Classical.choice, Quot.sound. The verified ZIP digest, exact source/goal digests, raw compressed receipt and audit log are archived beside `runs/20261205T0055Z-quotient-incidence/checked-47459113001.json`. The earlier real failure and its source log remain archived. The helper certifies only quotient-order divisibility and cardinality of the possible third-exponent fibres, not the analytic count or the root. The improved paper count and permuted thin-sector summability below 3/11 are self-reviewed, awaiting independent review. Continue on the genuinely three-large-exponent sector, growing supports and other defects; the general derivative remains open. This invocation ends with an unfinished research checkpoint, not a ready/publisher handoff. A successor must use its own fresh fence.


## Uniform growing-support count and large-gcd sector (generation 4)

Read `runs/20261205T0124Z-rank3/growing-support-and-gcd.md`. The new paper proof bounds min(ℓ,r)≤2^36 without assuming only five Fermat primes. Tracking log-base constants in the previous reviewed incidence argument gives uniform O(Λ³ J^(5/3) C^(11/9) log²J), hence convergent true weight even when the larger odd base grows, provided R u^(11/9)≤M^(1/3−ε). The checked exponent-radical lemma also gives the complementary sector R≤A M^β, gcd≥M^δ with 3δ>1+β, including balanced large exponents. These are paper deductions awaiting independent review; balanced small-gcd triples and the full derivative remain open. A standalone Lean request checks the finite loss-product/numeric threshold from explicit hypotheses; inspect the actual verdict before crediting it. No root release or publisher handoff.


## Multiple thin coordinates and growing positive defects

`runs/20261205T0124Z-rank3/growing-positive-defects.md` proves on paper that for a fixed finite support of any rank d≥2, the actual positive-defect raw weight converges when the product B* of all exponents outside two chosen coordinates is ≤M^γ, k≤exp(M^κ), and κ+14γ/9<1/3. This works for fixed a,b, does not assume squarefree m, and pays the harmonic sum over k and the deleted log mass of p|k. General k uses fixed-fibre lattice counts, not homogeneous quotient divisibility. Independent review pending; negative defects and the full root remain open. Run 47461930525 is checking the separate finite factor-loss/numeric threshold; pinned input readback, compiler and isolation preflight passed, but no Lean verdict at this checkpoint. Existing PR193436 and proposal189032 remain open and unmerged; the canonical exact-byte read encountered HTTP429, so no bypass/retry or new filing was made.


## Signed defects and shell-sensitive packing (generation 5)

Actual [run 47461930525](https://github.com/tharunekam/math-work/actions/runs/47461930525) passed all three isolated Lean invocations with standard axioms; downloaded ZIP SHA-256 and CRC verified. See `runs/20261205T0124Z-rank3/checked-47461930525.json` and adjacent raw compressed receipt/audit. This certifies the finite numerical helper only.

Read `runs/20261205T0350Z-signed-shell/signed-thin-product.md`: whole-box packing at small subgroup orders cancels Q(K), improving the per-defect B exponent from 14/9 to 11/9 for arbitrary affine k. Absolute prefix gaps extend the result to negative defects at 3/4 and nonsquarefree reduced denominators. At fixed support, signed weight converges for κ+11γ/9<1/3, polynomial defects permit γ<3/11. Paper proof pending independent review. New pinned finite helper request pending; inspect actual verdict. Balanced triples, growing support and full root open. Both upstream PR193436 and proposal189032 remain open/unmerged, exact heads unchanged; no duplicate filing or canonical acceptance claim.

The new exact [run 47476213625](https://github.com/tharunekam/math-work/actions/runs/47476213625) (job 145536192777) has passed immutable candidate/goal readback, pinned compiler installation and isolation preflight, with trusted Mathlib restoration/build in progress. No Lean result yet. Do not dispatch another copy; retrieve the artifact on legitimate resumption.


The signed-shell finite lemma passed all four checks in [run 47476213625](https://github.com/tharunekam/math-work/actions/runs/47476213625). The [checker receipt](runs/20261205T0350Z-signed-shell/checked-47476213625.json) records the three standard axioms and one redundant tactic warning. The [independent paper review](runs/20261205T0350Z-signed-shell/independent-review-signed-shell.md) checked the incidence estimates and found a missing domain specification. The revised theorem states κ,γ≥0. With negative κ the proof gives max(κ,0)+11γ/9<1/3. The equality endpoint and the registered derivative theorem remain open.


The unrestricted small negative-defect classification at attained rational centres is in `runs/20261205T0532Z-neutral-cofactor`. It separates every sufficiently close neutral multiple as d times its single largest prime and excludes it from strict crossings. The new Lean request checks the exact arithmetic input. Verify its kernel receipt before updating its status.


For any solution of 4φ(m)=3m+1 with 5 dividing 4φ(m), that number has at least four distinct prime divisors. The [paper and exact certificate](runs/20261205T0536Z-fermat-support) exclude all exponent sizes and all choices of the third prime. The independent computation gives the smallest lower bound in the 2,5,7 case. The [neutral-cofactor argument](runs/20261205T0532Z-neutral-cofactor/neutral-cofactor.md) now proves every strict negative crossing misses the neutral core for every rational centre in (0,1), at every defect size.


The first neutral-cofactor check localized its failure to the proper-divisor sum at line 15. The repair gives the sum identity and monotonicity step explicitly. The guarded expected type is byte-identical. The cototient square bound also occurs in the upstream step oeis-a053194.R1.H1 by @ehsanmok. The neutral-core decomposition and its application to rational crossings are the present subject.


The exact-rational 5-support certificate now has a Lean candidate in the same folder, with an independently expanded expected statement. The runner serializes this job after the repaired neutral cofactor check. The last step explicitly assumes the Euler comparison for an actual m.


For every solution at unit defect whose N is divisible by 17, N has at least four distinct prime divisors. The [last remaining case](runs/20261205T0536Z-fermat-support/seventeen-residual.md) eliminates the entire {2,7,17} family with exact residue and Euler-product bounds. The [independent review](runs/20261205T0536Z-fermat-support/seventeen-independent-review.md) reproduced all 320 exclusions with direct modular powers. A [separate Fermat-prime estimate](runs/20261205T0536Z-fermat-support/fermat-third-prime-bound.md) bounds any companion prime r<2F+7 for F≥17, with r<F+5 when r≡1 modulo 3. The fixed exponent restriction is absent from these statements.


Lean accepted MathFleet.W28.neutral_cofactor_packet in [run 47485060070](https://github.com/tharunekam/math-work/actions/runs/47485060070). This certifies the cototient square bound, the exact coprime neutral-multiple identity and its prime-and-size equivalence for every positive pair of coefficients under the stated hypotheses.


Lean accepted MathFleet.W28.FiveSupport.five_support_certificate in [run 47485185478](https://github.com/tharunekam/math-work/actions/runs/47485185478). The kernel verifies the finite Euler products, all finite geometric-tail estimates, the numerical exclusions and their contradiction from the Euler comparison for an actual input. The full structural comparison for all m is proved in the accompanying paper.


## December 5 two-prime classification

See [the current results](CURRENT_RESULTS.md) for the five exact values of m, finite certificates, independent review, and status of the full derivative question.

## December 5 analytic reduction and ordinary three-prime classification

The live generation-seven claim was verified at a87e5e4fd9bfcb483ea5e4d2f43019b0330a26dd. Read CURRENT_RESULTS.md for the two half-window tests and the 36 exact ordinary supports. The root remains open. The publisher retains the MO259626 hold for upstream PR 193436. Its file remained absent at upstream cecfaa30a3a051bed13c56bb1654a58f893f4778.
