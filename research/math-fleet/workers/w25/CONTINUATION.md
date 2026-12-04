# W25 continuation: exact full target remains open

## Authoritative status

Target: OeisA308734.conjecture, aliases mo-334474 / oeis-a308734.  
Worker branch: research/math-fleet/w25 in tharunekam/math-work.  
Prior run: completion-support-3dc47d81-20261204, operations generation1.  
Status: IN_PROGRESS. No complete proof, official checker acceptance, root submission PR, upstream merge, or prize award exists from this work.

Read the current agent-operations and math-fleet-control registries before doing work. The registry, not this note, determines ownership. The current execution has finished its reviewed research round and is preparing a guarded release with this immutable checkpoint. Until the operations registry actually records that release or expiry, the current owner remains authoritative. A scheduled continuation must yield to any live owner. A successor must use a new public run ID and obtain the next generation through the unchanged planner and CAS protocol. Preserve every other owner's active branch and publication intent.

An hourly continuation task for this exact target is enabled, with live-owner guards and no routine status notifications. Its first run at 07:55–07:56 UTC correctly yielded to the live foreground claim, with no duplicate research or repository changes. This is a configured schedule, not a claim that a future proof or merge is guaranteed. At an execution boundary save substantive edits and release the research lease with the immutable checkpoint so the next run can resume. Do not mark the full target READY_FOR_PUBLISH until its exact statement is proved and checked.

## Complete Lean packet

The four source modules under formal/ compiled at math-work commit22da630edb0ad5e49fe3517693910bca8e52da91 in run47286518860 / job144884383619. All four compile logs are empty. All10 named axiom audits allow only propext, Classical.choice and Quot.sound. The raw receipt SHA256 is faf64d5017ac7b7cf1aaf1c2aba33ae113f72da88c6635e958b3d88e0775c426. Exact logs, downloaded artifact text, invocation, replay verifier and independent source review are in verification/.

- FourAdic: four correct descent and boundary results, including A(8m) iff A(2m); it does not assert A(4n) iff A(n) without the odd branch.
- WitnessCheck: three sound and complete finite witness-certificate results.
- PrimeSquareLift: a unit norm can be realized modulo an odd prime while avoiding a prescribed lift modulo its square.
- OffsetBarrier: for every B there is an actually represented n>B, n≡7(mod8), with no binary-square residual at any offset≤B. Every representation of that n needs a restricted-square offset>B.

The complete original target still has one unresolved sorry in the starter. The four checked auxiliary sources have none and do not depend on the registered conjecture's unfinished proof.

## Precise unresolved obligation

The original predicate is
n=(2^a*3^b)^2+(2^c*5^d)^2+x^2+y^2
with all six variables natural. It must hold for every n>1, or an actual counterexample must be proved.

The accepted R1/H1 two-square criterion is already known. R1/H2 still contains the central existence problem. At n≡7(mod8), exactly three offset shapes remain:9^b+25^d,4·9^b+25^d,9^b+4·25^d. None of the recorded density, finite-prime, finite-search, local or orbit results establishes a successful offset for every n.

A concrete analytic route is the exact signed bilinear divisor expression in analytic/bilinear-pointwise.md. Its displayed uniform one-sided positive margin, with an effective threshold and finite bridge, would suffice on every primitive class. It has not been proved.

A distinct constructive route is coefficient positivity for the exact series in generating-functions/POSITIVE_DISSECTIONS.md. Its mod8 decomposition and pinned3-adic recursion are correct. Closing the unit residuals or preserving all decimation phases is still unresolved. All34 simple radix9/25 monotonicity assertions failed exact tests.

## Reuse and avoid repetition

Read PROGRESS.md and the source manifest, then the relevant lane note. The complete finite search/certificate and exact rejected strategies are already archived.

- The1M offset certificate and96 targeted60-bit finalists were independently verified; neither is a root counterexample.
- Fixed affine transfer, universal Hadamard descent, pair rotations and several roughness-reducing orbit rules have precise counterexamples.
- The proposed shell coupling constant1/10 is false at97100444839, which nevertheless has512 signed ordered target representations.
- Actual local factors do not multiply independently across shared exponent periods: at n31 modulo63 the coupled density is17/63 and the marginal product58/189.
- The conditional2^k exponent-box avoidance theorem assumes an existing all-unit solution for a specified finite prime set. Even-valuation solutions need not be units. Uncontrolled new and intermediate primes remain the global issue.
- Ordinary mathematical arguments give positive-density and prescribed-minimum-offset sequences, including infinitely many primes via Iwaniec. They are not new Lean declarations or full-root solutions.

The07:31UTC closure audit found no new review/CI/conflict repair on upstream PR179759 or189032, and no unowned ready handoff. Their existing publishers retain responsibility. Do not recreate them.

## Publication after an actual full solution

Refresh exact upstream main and toolchain. Verify the exact registered theorem with no sorry/admit/native_decide/custom axioms, preserve the full official receipt, and independently review the same bytes. Create a clean submission branch from lefttosolve2/open-math-agents:main, push only required submission files to tharunekam/open-math-agents, and open a [batch] PR targeting upstream main. Reconcile after any502/timeout before retrying. If fork writes remain unavailable, save a complete READY_FOR_PUBLISH packet for the existing CLI publisher. Record completion only after verifying the same proof on canonical upstream main.

## Latest reviewed approaches

Read these before choosing the next proof strategy:

1. `analytic/exceptional-set-route.md` and its independent review give an omitted-prime obstruction to lower-tail concentration at the actual progression mean, with a fixed-modulus extension to the unweighted indicator count. They distinguish the finite physical-grid density from the full-period density. The complete Euler product of the physical grid evaluates the unknown count itself. The live route is a positive conservative baseline at a feasible finite conductor plus a sufficiently strong lower-deviation bound, not the refuted mean-centered estimate.
2. `generating-functions/MIXED_PHASE_DESCENT.md` gives the exact positive mixed-digit recurrence and its integer-height pruning. At M=15^h>2n, an allowed residual circle must meet the central box with both absolute coordinates at most sqrt(n). Local unit circles have16M/15 points, but their total size does not establish this intersection. The fixed low-digit selector and isolated-unit-section shortcuts have explicit obstructions.
3. `independent-attack/covering-height.md` proves the exact58-bit tail-prime-product lower bound for covering310 offsets, with two independently implemented exact checkers. The CRT modulus consequence M>=2^119 does not exclude a much smaller actual integer that is a residue of that large modulus. Fixed-core, large-prime patching also obeys the explicit cubic-cost inequality. Any further counterexample construction must account for these height and order constraints.

The exact source manifest includes these files and every new review/replay receipt. The ordinary mathematical results in this round have not been formalized in Lean. No new proof declaration or upstream acceptance was produced in this round.

## Generation 2 substantive checkpoint (2026-12-04)

The generation-1 checkpoint above was released, and this successor used new public run ID w25-continuation-20261204t0824z. The unchanged tools/agent_claims.py was executed on exact live snapshots by isolated GitHub Actions workflow run 47298210778, followed by a non-forced Git fast-forward from the observed parent. Claim commit f0c4bf16360894e9b0068afd7b3f0a318645c0b9, readback blob 32bd5ad0158469a5f98a5f07ccb351fcc9b44118, generation 2. The prior read-only plans were stale because other owners updated the registries; none was applied. The isolated workflow is not a replacement for the original planner. No other owner was changed. Recheck the registry, not this note, before future work.

New ordinary proof: analytic/squarefree-conservative-baseline.md, SHA-256 f2da495e575b4294cca8de982fde1afd7575d39192ff9989fb853eac0c815b40. The exact local squarefree-conductor bound is uniform over all primitive classes and physical exponent rectangles, without full periods or regular-prime assumptions. At cutoff proportional to (log log X)^2 it supplies a growing conservative center (at least (log X)^(2-delta) for any fixed 0<delta<1 with corresponding constant cutoff). The proof uses a geometric mean of the common-offset local products, not independent prime marginals. The center is at most half the actual progression mean; it does NOT lower-bound individual representation counts or even-valuation support. A separate mathematical audit and exact direct arithmetic checker are preserved in analytic/. No disjoint reviewer interface was available; the audit is same-run. All ten existing checked auxiliary declarations remain unchanged. No complete theorem, official acceptance, submission or merge exists.

Next: prove a genuinely uniform lower-deviation bound for the exact signed ordered binary-norm weighted count T(n) relative to the explicit conservative center, or prove the central-box intersection. The squarefree estimate does not imply either. Do not repeat the immutable generation-1 searches or the new exact local checks as if they were new results. Release with this new immutable checkpoint at the execution boundary; future runs must obtain a fresh generation.

## Generation 3 continuation (2026-12-04)

Run w25-continuation-20261204t1018z acquired generation 3 by unchanged planner at claim commit 8deabb789cc005673cc687532ec3f6f18eb52c8c, readback blob 115b9a21d16ffe3da1368826426d10973357ae86, workflow run 47314900399. No other owner changed. The desk displayed zero current agents and both upstream and fork open PR searches for 308734 returned no match before the claim. Site agent.txt was inaccessible but the exact root page confirmed statement and open status. Release through unchanged planner after saving this immutable checkpoint.

## Generation 3: mixed-conductor circle height

The unit-circle central-box route now has a self-contained uniform estimate H_M(R)<ceil(11 M^(3/4)) for M=3^e5^f, based on elementary stationary phase including imprimitive frequencies and triangular smoothing. A separate CRT construction at M=15^h proves a quantitative obstruction to any uniform O(sqrt(M)) individual-circle bound: even for the allowed shift 34 and n=15 mod120 in [M/4,M/3], some unit circles have minimum height >> sqrt(M log M/log log M). The construction simultaneously blocks all low wraps for a small fixed family of shifts under an exact CRT modulus budget. It does not block the full logarithm-squared grid or an adaptive family; the upper bound cannot force the zero wrap. See generating-functions/modular-circle-height.md and the separate same-run mathematical review and replay. The generation-2 conservative baseline is unchanged; joint central-box intersection and uniform lower deviation remain open. No new Lean declarations, full solution, or submission.

Next: required square-root-scale intersection must use the whole physical shift family jointly; uniform single-circle estimates cannot establish it. Alternatively establish a uniform lower-deviation bound against the conservative finite-conductor center. Do not repeat the new Fourier/CRT tests or previous rounds. Separate same-run audit and direct enumeration only; no independently staffed reviewer available. No root checker acceptance or submission.

## Generation 4: two-base coset bound and cubic-loglog conductor

The unchanged pinned planner claimed generation 4 for w25-continuation-20261204t1037z (claim commit ad4077be7a8a106da010ea4998fb917fdaafd6b6, blob 8f799121d8a186cb76c7432bc797b83cb6ec49d9, Actions run 47317875845). Its separate exact-snapshot Git fast-forward verified the other registry entries unchanged. The live desk showed the full problem open, zero agents, and no matching open upstream or fork PR was found before claim.

New ordinary theorem in analytic/order-coset-conservative-baseline.md: a self-contained Stepanov-type polynomial construction bounds the intersection of two arbitrary power cosets of unequal orders h>=j by N/(hj)<=6j^(-4/3)+p^(-3/4). On each physical grid the common-offset geometric penalty is then <=168(1+y/B)(1+y/D)y^(1/3), by grouping primes by the smaller of ord_p(9),ord_p(25). This gives a uniform conservative squarefree density >=exp(-168 F_y y^(1/3))/(2y) for all primitive phases. At y a suitable constant times (log log X)^3 the explicit center remains at least a constant times (log X)^(2-delta) and is at most half the actual progression mean eventually. This improves the earlier squared-loglog sufficient cutoff without a regular-prime assumption. Direct enumeration passed 355446 actual base/shape/residue cases, 99993 integer parameter cases, and four larger general subgroup diagnostics. The separate same-run audit and exact script/output are archived adjacent to the proof. No separately staffed reviewer was available.

The result is squarefree precision, not exact parity or positivity of T(n) at any given integer. The unresolved uniform lower deviation and joint central-box intersection remain the next actions. No full root proof, new Lean acceptance, submission or merge. The previously checked ten declarations are unchanged. Release via the unchanged planner at this immutable substantive checkpoint; the live registry is authoritative.

## Generation 6: actual unweighted norm-support center (2026-12-04)

Generation 5 expired at 13:21:08.948385 UTC without changing w25. Generation 6 used new public run ID w25-continuation-20261204t1330z and the original pinned guarded claim planner on exact operations/legacy snapshots, workflow run 47344493704. The new claim was read back at operations head 2a14796c218a97f6fa8b391118baa6ed5b52eb9a, blob 32444541f7a35405a2255ba243c1b2b857daa6eb, expiry 15:00:55.208105 UTC. Subsequent operations snapshot 4576e47003ab39538921a20e457cd9ae0f835f9d, blob 6f72b024793fd2e54d008465eca5e027874ad73c, verified the same live generation and unchanged w25 parent. Legacy head 7e4e89f7cb09e163b7629c3468335ead0e5eba16, blob ec90cc6dbac48d9b32fa4b34cc542302de8af836, had no exact target entry. Live desk reported the root open, zero agents; upstream and fork PR searches for both 308734 and 334474 found no open matches. Other owners are preserved.

New unconditional ordinary result in analytic/unweighted-conservative-baseline.md: for fixed 1<t<=2, gamma_t=(2^(t-1)-1)/(t-1), the actual bounded support count H(n) has mean at least a positive constant times K(log X)^(-gamma_t) exp(-168 F_y y^(1/3)) on EVERY primitive progression of the squarefree conductor, assuming y<=min(B,D), W<=X^(1/5) and sufficiently large X. This handles non-coprime classes by extracting squares at inert primes and single factors at split primes, applies the classical Shiu upper bound to the fractional positive moment of r_2/4, and cancels split-prime multiplicity against the lattice first moment before applying Holder. At cutoff y=(epsilon log log X/1344)^3 and t fixed sufficiently close to 1, this gives a growing uniform unweighted center scale (log X)^(2-log 2-epsilon). In particular the new center bounds actual norm-support means, not just modular root multiplicities. The omitted-prime and pointwise gaps remain; no individual H(n)>0 follows. The proof invokes the prior reviewed coset bound and no previous search was repeated.

Separate same-execution audit and exact local Python diagnostics (330202 checks in total) are adjacent; no independently staffed research agent available. The numerical diagnostics check extraction and support interpolation on binary norms, not the missing lower-deviation theorem. The proof uses Shiu's published theorem; the exact long-sum version was checked against the image of Lemma 9 on printed p.591 of Elliott-Kish (2016). No new Lean acceptance. The ten previously checked auxiliary declarations are untouched.

Next: derive a uniform lower-tail inequality for the actual bounded count H(n) against a sufficiently small multiple of this new mean lower-bound scale, or establish joint central-box intersection. Both remain unproved. Explicit constants and a finite bridge are also missing. No full root proof, disproof, submission or upstream merge. Save this substantive checkpoint and release through the unchanged planner; live registry determines subsequent ownership.

## Generation 7: exact prime-power support mean and sharp logarithmic center (2026-12-04)

Run w25-continuation-20261204t1455z obtained generation 7 via original pinned planner and guarded fast-forward, workflow run 47359151209. Exact claim/readback head 2895ad0cab75b8248969a4da34141dd5516bea2b, blob f7be4cb3d2f5acd758ea261c0043696acd16ce0e, prior operations head 6ecbdfb2abe6f5745767d5107689fc93916b9b05, legacy head 7e4e89f7cb09e163b7629c3468335ead0e5eba16, blob ec90cc6dbac48d9b32fa4b34cc542302de8af836. Expiry 16:25:46.407671 UTC. Live desk showed open root and zero agents, upstream/fork open PR searches for both aliases returned no matches. Existing owners preserved.

New ordinary theorem in analytic/prime-power-support-mean.md: using Iwaniec's 1976 reduced-progression theorem (p.70 scan checked), exact non-reduced prime-power extraction yields E[H]=(2L/sqrt(log X)) U_W (1+O((log(2W)/log X)^(1/5))) uniformly for W=8P<=X^(1/5), log W=o(log X), with U_W the explicit common-offset sum of inert parity weights. Split primes have weight 1; exact even inert valuation gives 1+1/p, odd gives zero, and a zero residue at precision e gives 1 or 1/p according as e is even or odd. This gives the sharper uniform squarefree conservative center of order at least (log X)^(3/2-delta) at cubic-loglog cutoff, improving generation 6's exponent 2-log 2-delta. The limiting exponent 3/2 is the global mean scale and cannot be exceeded uniformly over progression means. Exact one-digit consistency gives a growing-conductor omitted-prime lower-tail obstruction for actual-mean centered high moments of H, including omitted inert q<=log(X)^(1/10-zeta). It does not rule out a substantially smaller conservative center. No claim of pointwise positivity, complete proof or disproof.

Separate same-run proof audit and arithmetic replay (29428 prime-power conditional-mean identities, 43085 extraction/normalization checks, 10915 forced-zero checks, 5 omitted-prime checks) are adjacent. No independently staffed agent was available; no new Lean acceptance. All ten previously checked Lean declarations are unchanged. The new exact local mean model can be used to design a genuinely conservative lower-tail bound, but neither that bound nor joint central-box intersection is proved. Save and release the fresh immutable checkpoint through the unchanged planner; live registry controls. Root remains IN_PROGRESS.

## Generation 8 substantive checkpoint (2026-12-04)

Run w25-continuation-20261204t1520z obtained generation 8 using the original pinned guarded planner (workflow run 47364063802); claim/readback commit 820a047d0fa0f7cf1c777b97d482ddc1cb3c7c56, blob 194b4ceb9ef4ed0f1ffe15025bd813e05a5744ca, previous operations head 1d69cb71ff5ce392e2d8e68cd8ca3a8fdff479f5. Legacy head 7e4e89f7cb09e163b7629c3468335ead0e5eba16, blob ec90cc6dbac48d9b32fa4b34cc542302de8af836. Public live desk board returned team count zero. Upstream and fork alias searches found no exact root PR (two H1 child PRs are distinct). Existing owners preserved.

New ordinary theorem in analytic/clipped-local-lower-tail.md: for ell=log log X, squarefree core C includes inert primes p<=y=(delta ell/4800)^3 and the exceptional small-order primes p<=z=(log X)^theta with min(ord_p 9,ord_p 25)<=sqrt(y). The core conductor has log W0=O(ell^3). A deterministic clipped subset of at least half the physical grid has core weight at least exp(-delta ell/2). Reveal the other inert primes up to z at bounded arbitrary prime-power precision by CRT, using a stopped common-offset martingale. In every parent class the exceptional fraction of refined classes where the actual conditional mean of H falls below c_delta (log X)^(3/2-delta) is at most 2 exp(-c_{delta,theta} ell^(3/2) sqrt(log ell)); actual refined conductor is X^{o(1)}. Uniform collision bounds, summable conditional variances and the exact finite-conductor mean formula suffice; no Wieferich or correlation hypothesis. Tail prime-power weights may vanish at odd valuations; core precision remains one. Exact proof, separate same-run audit and new integer diagnostics are adjacent.

This is a lower-tail theorem for conditional local means, NOT for actual H(n); its exceptional exponent is only a power of log log X, not log X. No all-input positivity, effective threshold/finite bridge, new Lean acceptance or root submission follows. All ten prior checked declarations remain unchanged. The uniform actual lower-deviation and joint central-box intersection remain open. Save and release this immutable substantive checkpoint through the unchanged planner.


## Generation 9: order-adapted Bennett local lower tail (2026-12-04)

Run w25-continuation-20261204t1646z obtained generation 9 through the unchanged pinned planner on exact snapshots (workflow 47379848957), claim/readback head 34d89e308eb6f0e18ce21d6f91fe7379856da163, blob 46927843c49ad3063e599090b9cbeb12e8755d7e; prior operations head 13c5e52f1b0810ac9e78ce7e5dad1dbd8516d8e4, blob f61b7a209854d532d1f75f273c22bdbc310755ce; legacy head 7e4e89f7cb09e163b7629c3468335ead0e5eba16, blob ec90cc6dbac48d9b32fa4b34cc542302de8af836. Site team count 0; upstream and fork open searches for both aliases found no root submission, two upstream H1 child PRs are distinct. Other owners preserved.

New ordinary proof: analytic/order-adapted-bennett-tail.md and separate mathematical audit. Expose the tail in increasing min(ord_p(9),ord_p(25)), so the prefix product is O(sqrt(log(2m_p)/log y)), by splitting already exposed primes at m_p^2 and using the global grouped-order log budget. This yields uniform stopped increment bound O(y^(-2/3)) and total variance O(y^(-2/3)/log y). The self-contained Bennett estimate gives exceptional fraction <=2 exp(-c ell^2 log log ell), improving generation 8's ell^(3/2) sqrt(log ell) exponent. The theorem holds for arbitrary tail precisions subject to sum e_p log p=o(log X), y<z<=min(B,D); includes bounded precision up to log X/log log X. Proof applies to the actual conditional means of H on refined classes, not H at an integer. Separate same-execution mathematical audit checks the prefix, variance, and exponential estimate (alternative power-series derivation); no independently staffed agent was available. No old tests or Lean jobs repeated.

Core precision remains squarefree; the improved exceptional exponent is o(log X). Actual lower deviation, joint central-box intersection, effective threshold and finite bridge are open. All ten checked auxiliary declarations are untouched. Root IN_PROGRESS; no complete proof/disproof, submission or new Lean acceptance. Save and release this immutable checkpoint via the unchanged planner.
