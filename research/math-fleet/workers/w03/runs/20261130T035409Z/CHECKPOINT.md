# Accepted integrality and sign-research checkpoint

All project changes are confined to `tharunekam/open-math-agents`.

## Completed

The owner's exact all-index integrality theorem is accepted after independent endpoint and actual-receipt review: source [154cc07a](https://github.com/tharunekam/open-math-agents/commit/154cc07acfd97da6c42f3e215ccd9e7ce88f49b7), [run 46362039687](https://github.com/tharunekam/open-math-agents/actions/runs/46362039687). Its assumptions are precisely n>=2, prime q, and q>n. All 28 modules and the axiom audit passed; 198 audited declarations include definitions and reused helpers.

The broader prime-cover theorem also passed: source [d9103ed0](https://github.com/tharunekam/open-math-agents/commit/d9103ed09e840b236eb2a711eb3f76a130ea5e91), request [1c30c7d0](https://github.com/tharunekam/open-math-agents/commit/1c30c7d045709000000cd5a5652c84b9d659c3a1), [run 46363401032](https://github.com/tharunekam/open-math-agents/actions/runs/46363401032). Its nine selected declarations and nine literal guards passed. The w03 continuation has now accepted 26 selected helpers across five batches. This count must not be added to the owner's 198 as disjoint new theorems.

Both packets have independent checks of actual archive checksums, source and request identities, compiler exit codes, and allowed-axiom reports. The source and evidence are recorded under [integrality](integrality/SCOPE.md) and [kernel evidence](kernel/README.md). No additional unchanged integrality run is required.

## Ordinary sign results

The [positive-strip proof](nonnegativity/positive-strip-extension/POSITIVE_STRIP_EXTENSION.md) establishes Q_(r,r+delta)>0 for every even r>=2 and every integer 0<=delta<=30. Its exact rational certificate contains 495 positive Newton coefficients and 225 positive boundary values; an independent arithmetic replay and mathematical reviews passed. Together with Q_(2,n)>0 for all n>=2, this proves positivity of the complete expression for 2<=n<=34 and every admissible prime q.

The [uniform quadratic-tail theorem](nonnegativity/ones-region-research/QUADRATIC_TAIL_AND_REFINEMENT_OBSTRUCTION.md) proves, for delta>=1, even r>delta, and 9(r-delta+1)>=16delta(delta-1),
Q_(r,r+delta)>=alpha_delta/(10*2^delta*delta!*(r-delta)!)>0,
where alpha_delta=(2+(-1)^delta)/3. In particular every even r>=2delta^2 qualifies. This proof is uniform over all excesses. Root and independent mathematical review passed. The same packet proves a universal obstruction to positive immediate-refinement pairing and a limited two-step compensation identity.

The [sharp dyadic criterion](nonnegativity/sign-recurrence-review/SHARP_DYADIC_CRITERION.md) reduces a sufficient route to nonnegative odd base values and A_(2m)>=A_m/4. The constant is sharp for abstract recurrence sequences. The actual hypotheses remain unproved. A [prime-divisor obstruction](nonnegativity/sign-recurrence-review/analytic-route/PRIME_DIVISOR_OBSTRUCTION.md) shows why termwise positivity of its divisor summands cannot establish that average inequality.

These are ordinary mathematical results supported by exact arithmetic, not Lean-verified sign theorems.

## Still unresolved

All-index nonnegativity remains open in this work. The entire fourth-order component at n=106 is negative, so a full proof must allow cancellation between components. The positive strip and quadratic-tail region do not cover all components or establish positivity of their total for every n.

The [literature consistency review](nonnegativity/literature-status-review/TRIAGE_LITERATURE_STATUS_REVIEW.md) separates the published integrality result from the sign conjecture and from the different alternating-neighbor conjecture that was disproved. No novelty, full catalogue closure, or official-checker acceptance is claimed.

The next work is an aggregate sign argument that controls the remaining cancellations. Active research is studying prime-extension identities and globally allocated refinement blocks, without repeating unchanged kernel checks or broad finite scans.

The [bounded isolation review](audit/ACCEPTED_CHECKPOINT_AUDIT.json) records the selected-file checks. Project mutations remain in this repository; the pinned public Lean/Mathlib dependencies are compilation inputs only.
