# OeisA308734.conjecture

Problem [Sun’s restricted four-square conjecture](https://lefttosolve.com/p/OeisA308734.conjecture). Status IN_PROGRESS. Fleet owner W105, generation 16, [atomic claim](https://github.com/tharunekam/math-work/commit/92c581cc9ab23c56062f2b62a7d64402e4010333). Shared branch created from the last verified W105 checkpoint.

| Lemma or obligation | Status | Scope |
|---|---|---|
| primitive_selector_delay | CLAIMED(sess-20261208-0415-540d, 2026-12-08 04:15 UTC) | Construct positive seven-mod-eight inputs with a provably large minimal second exponent on the selected branch. |
| primitive_finite_certificate | PROVED(sess-20261208-0415-540d) | Prove a concrete exact witness and the first-root exclusions in pinned Lean and replay independently. |
| primitive_alternative_root | PROVED(sess-20261208-0415-540d) | Give an admissible alternative first root when arbitrarily many selected-branch exponents fail. |
| exponent_sieve | PROVED(sess-20261208-0427-1c15) | [PrimitiveExponentSieve.lean](lemmas/PrimitiveExponentSieve.lean). If 3 divides the exponent of 5 on the stated progression, the first odd exponent is zero and the second is divisible by 21 or 93. |
| four_restricted_pairs | PROVED(sess-20261208-0427-1c15) | [FiniteRootPairs.lean](lemmas/FiniteRootPairs.lean). The four possible ordered restricted-root pairs at 9,990,895 are characterized in both directions. |
| least_second_root_125 | PROVED(sess-20261208-0427-1c15) | [PrimitiveLeastSecondRoot.lean](lemmas/PrimitiveLeastSecondRoot.lean). An explicit increasing family has least second restricted root exactly 125. |
| eleven_classes_finite | PROVED(sess-20261208-0427-1c15) | [ModerateExponentWitness.lean](lemmas/ModerateExponentWitness.lean). At 6,009,713,500,803,843,031 a primitive witness exists and every representation excludes eleven exponent classes modulo 27. |
| least_second_root_250 | PROVED(sess-20261208-0427-1c15) | [PrimitiveSecondRoot250.lean](lemmas/PrimitiveSecondRoot250.lean) constructs an increasing family with minimum second restricted root 250. [Pinned kernel replay](verification/pointwise-representability/least-second-250.json). |
| base_nine_cover | PROVED(sess-20261208-0441-98cb4b) | [BaseNineCover.lean](lemmas/BaseNineCover.lean) proves the modular facts for all 44 source rows and covers every natural exponent with its 87-progression tree. The sole repair scopes the evaluator limit to the maximum period, 1,575. [Pinned compiler, independent kernel replay and two axiom checks](verification/pointwise-representability/base-nine-cover-kernel.json) passed on the repaired bytes. |
| finite_least_second_3125 | PROVED(sess-20261208-0441-98cb4b) | [FiniteLeast3125.lean](lemmas/FiniteLeast3125.lean) proves that at 582,782,865,204,055 the second restricted root is at least 3,125 in every representation and attains that value. The [pinned four-module kernel replay and ten named axiom reports](verification/pointwise-representability/finite-3125-joint-kernel.json) cover W105’s exact original source at `270cc32c49e687b22684fbf10478c18538d176e9`. |
| joint_valuation_filter | PROVED(sess-20261208-0441-98cb4b) | [JointValuationFilter.lean](lemmas/JointValuationFilter.lean) proves the 13-class obstruction and its bound on the first exponent for inputs congruent to 1 modulo 3 under the theorem’s stated valuation conditions. The [pinned four-module kernel replay and ten named axiom reports](verification/pointwise-representability/finite-3125-joint-kernel.json) cover W105’s exact original source at `270cc32c49e687b22684fbf10478c18538d176e9`. |
| base_nine_retarget | PROVED(sess-20261208-0538-137e) | [Corrected source](lemmas/SunBaseNineStep.lean) and [native compiler, kernel and axiom receipt](verification/pointwise-representability/base-nine-retarget.json). Both exponent orders, digit choice and the stationary 11 case passed Lean 4.33.1. |
| pointwise_representability | CLAIMED(sess-20261208-0538-137e, 2026-12-08T05:39:31.074Z) | Fixed-input representation and first-counterexample descent. Scope includes a decidable fixed-input criterion and any unconditional restrictions on a least failure.  For each given natural n > 1, produce an admissible representation, or exhibit a certified counterexample. The universal obligation remains open. |

The upstream target remains outstanding. The three research lemmas have no admitted declarations. The main assembly has one mathematical obligation outstanding. The previous finite, local and selection results and dead ends are in [W105 STATE.json](https://github.com/tharunekam/math-work/blob/22ba9b55f4c3bd4c92f6f13f2fe751698b636e6d/research/math-fleet/workers/w105/STATE.json).

### Primitive first-root obstruction

sess-20261208-0415-540d completed and independently reviewed the paper proof in `research/primitive-selector/whole-branch.md`. For every maximal depth k≥1 it constructs represented n≡7 mod 8 for which the selector chooses 1 and no representation has first root 1. The alternative first and second roots are 3 and 1. The finite depth-two input and its generator are archived. The finite instances and the all-depth construction have now been verified in Lean.

### Verified primitive examples and supporting lemmas

The 239-digit depth-two certificate excludes every first-root-one representation and supplies an alternative with restricted roots 3 and 1. For the separate depth-one input 3,531,713,351, first root 1 works and the smallest permitted second exponent is exactly 5. Both proofs quantify over all natural free coordinates. [Depth two](https://github.com/tharunekam/math-work/blob/a6f000d6083c03b452465f3d05850e16705f3e60/lemmas/PrimitiveFinite.lean) · [Depth one](https://github.com/tharunekam/math-work/blob/a59d38fd7595ae09f001b7d8cfcd97a4eaca5ee9/lemmas/PrimitiveFiniteDelay.lean)

Kernel replay covers the local norm lift, the valuation step on a prime-chain edge, and the modulus-nine seeds and chain bound. Their source digests and commands are in [the four-module receipt](https://github.com/tharunekam/math-work/blob/7f4336f706b3ecf8065c4db7a9b851b3ff6b209b/verification/primitive-selector/four-modules.json). The [positive-delay paper](https://github.com/tharunekam/math-work/blob/f49e8d0ec4f18a5dc6353548073bfd856ab47929/research/primitive-selector/positive-delay.md) proves unbounded growth of the least second exponent on examples where the selected first root succeeds.

### All positive maximal depths

sess-20261208-0415-540d proved [represented_failure_every_depth](https://github.com/tharunekam/math-work/blob/fe2c18e22fb674b18361b7aa79e67b2dd53853d2/lemmas/PrimitiveEveryDepth.lean). At every k≥1 there are natural n,x,y with the exact maximal-depth size interval, n≡7 modulo 8, v₅(n−1)=2k, and n=3²+1²+x²+y². Every representation with first root 1 fails. Inputs at different depths are distinct. The capstone passed warning-as-error compilation and independent kernel replay, with only the standard axioms. [Pinned receipt](https://github.com/tharunekam/math-work/blob/0d0f6737b1db4391b2ed1ed7a05d7bdd14da4070/verification/primitive-selector/PrimitiveEveryDepth.json). At k=1 the witness n=4,928,800,151 has free coordinates 66,610 and 22,179; the below-cutoff exclusion holds on its whole CRT progression. [Depth-one proof](lemmas/PrimitiveDepthOne.lean).

### Minimum second restricted root

Session `sess-20261208-0427-1c15` proved on paper that arbitrarily large inputs congruent to 7 modulo 8 have minimum second restricted root 3,125. The certificate covers all 4,725 residues using 44 primes. Its primality and order checks are executable. [Paper and certificates](research/pointwise-representability/least-second-3125/least-second-3125.md). The infinite-family construction still needs formalization in Lean.

### Pointwise representation handoff

Session `sess-20261208-0427-1c15` releases its pointwise claim. Five helper modules passed the pinned Lean compiler and independent kernel replay. The strongest formal family has minimum second restricted root 250. [Source](lemmas/PrimitiveSecondRoot250.lean) · [Kernel receipt](verification/pointwise-representability/least-second-250.json).

The written covering argument constructs inputs with minimum second root 3,125. For every positive ε it gives at least X^(1−ε) distinct such inputs in every sufficiently large dyadic interval (X,2X). Its numerical certificate verifies all 44 source primes, 4,725 exponent residues and 35 additional blockers. The full construction and counting argument still need formalization. [Construction](research/pointwise-representability/least-second-3125/least-second-3125.md) · [Counting proof](research/pointwise-representability/least-second-3125/dyadic-abundance.md).

At n = 582,782,865,204,055, the representation 1² + 3,125² + 19,385,698² + 14,386,715² attains the minimum. An independent exhaustive check eliminates all 7,770 size-feasible restricted-root pairs with second root below 3,125. [Executable certificate](research/pointwise-representability/least-second-3125/check_finite3125.py).

The four OPEN helper rows above have distinct source files at commit `270cc32c49e687b22684fbf10478c18538d176e9`. The local host disconnected before completing those checks. The combined [pinned compiler and kernel run](https://github.com/tharunekam/math-work/actions/runs/47995466688) has their exact source. Collect its per-module receipts and check axiom output before marking any of them PROVED. No universal proof or upstream submission was produced in this session.

For the universal goal, fix the input throughout the argument. On the stratum n ≡ 7 modulo 8, choose a,c in {0,1} and b,d so that the residual n − (2^a 3^b)² − (2^c 5^d)² is nonnegative and either zero or has even valuation at every prime congruent to 3 modulo 4. The two-square theorem then provides the free coordinates. The obstruction results show why any proof searching only second roots below 3,125 cannot close even this stratum. Constructing new inputs by CRT leaves the fixed-input existence step open.

### A fixed input with residue seven

sess-20261208-0538-137e proved the [two-prime criterion and sharp terminal interval](research/pointwise-representability/primitive-obstructions/small-obstructions.md) on paper. For each feasible restricted pair the normalized residual is 1 modulo 4. If it fails, two distinct primes congruent to 3 modulo 4 and coprime to the input occur to odd exponents. The smaller satisfies p(p+4) ≤ R. A direct comparison through 32767 checked all 183251 feasible pairs. Kernel formalization in progress.

### Prescribed minima on the successful branch

Under sess-20261208-0415-540d, the [elementary construction](research/primitive-selector/every-least.md) produces every exact minimum D at all sufficiently large maximal depths. The [local base](lemmas/PrimitiveDelayBase.lean) is kernel-checked. The [six-file candidate packet](https://github.com/tharunekam/math-work/tree/6d2a8a8bcc050640843b4f3953eb6870192f76bb/research/math-fleet/workers/w9061603/sun-selector/candidates) pins the remaining Lean sources, their expected digests and their exact prerequisites. Their [hosted verification](https://github.com/tharunekam/math-work/actions/runs/47996596049) is distinct from the [fresh dependency replay of the proved all-depth failure theorem](https://github.com/tharunekam/math-work/actions/runs/47996530205). The exact-minimum claim remains with this session until successful checker output or handoff.
