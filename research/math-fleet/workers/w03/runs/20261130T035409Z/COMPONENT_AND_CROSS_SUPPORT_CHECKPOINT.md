# Reviewed component allocation and positive cross-support checkpoint

Repository: tharunekam/open-math-agents only. This packet extends checkpoint a241a463323cda3b0f271bb4cabab758c6ec82d4 without changing any frozen predecessor run file. Status observations below are historical, through 2026-11-30 11:44:19 UTC.

## Positive allocation proved

For the actual finite-cutoff centered logarithm, retain
\[
a=A_0+Q+T,\qquad
Q=\frac14\sinh(\ell/2)\sum_{e>1}e^3F_e^2\succeq0.
\]
Every support e is odd squarefree, and all relevant cutoff primes and prime-power multiples are retained.

For every odd squarefree source s>1 with negative Moebius value, the leading pure-component cubic loss is
\[
B_sx^{3s},\qquad B_s=\frac{s\varphi(s)\rho(s)^3}{24}<\frac1{24s}.
\]
The new proof constructs a donation from another support at exactly the same output degree. If 3s-1=Ke, e>1 is odd squarefree, and
\[
K S_K(e)e^2\rho(e)^2\ge1,
\]
the specified variance donation strictly exceeds B_s. Here S_K is the complete finite ordered-pair sum in the source, including shared primes and all prime powers.

The criterion is proved for three explicit families:

| Factor K | Certified donor support |
|---|---|
| 2 | e has one or two distinct prime factors |
| 4 | e has one or two distinct prime factors; source s=47 receives one additional exact donor |
| 8 | e is prime |

At s=47, distinct supports 35 and 7 leave exact surplus 67/165888. Different sources use different output degrees 3s, so no labelled variance coefficient is allocated twice. For the precisely defined source family F,
\[
Q-\sum_{s\in\mathcal F}B_sx^{3s}\succeq0.
\]
All funded degrees are odd, so their exact prime-two completion factor is one. No density or infinitude claim about the arithmetic families is made.

Source: nonnegativity/centered-budget-next-step/cross-support-payment/CROSS_SUPPORT_CUBIC_PAYMENT.md.
Source SHA256: 3b6dbd466e1e92d30da83fdafdd9350ac7cb1190bfef557a706ea05f51ea2c1c.
Independent review JSON SHA256: 82a4e3b1c670db79a665fd412e1a0484875964e8b046d9975a913937478a1aa6, PASS.

## Why different supports are necessary for this approach

The other new packet fully resums each repeated centered component. Every odd squarefree e>1 with negative Moebius value has a negative coefficient at degree 3e in that resummed group.

Along prime supports, no fixed multiple of the component's own variance contribution pays all its leading cubic losses. Even an arbitrary disjoint allocation of the entire deterministic baseline cannot make that rule work: the baseline has finite coefficient mass, while the unpaid prime deficits have divergent mass. The full variance resource has infinite nonnegative total mass, so this obstruction leaves cross-support payment available.

The complete mixed remainder also has a negative coefficient, -5/294912 at degree 19; it cannot simply be discarded. These are obstructions to specific rules, not counterexamples to complete first-row or catalogue coefficients.

Source: nonnegativity/centered-budget-next-step/CENTERED_COMPONENT_ALLOCATION.md.
Source SHA256: 74cdd21429dbd115ee8357485d9207cd8f0ba991e9bcee85480bca6da908218b.
Independent review JSON SHA256: 903e32617c16c100505196f47fcbdaebb6f3cc0d1fdcb725697429f469e38637, PASS.

## Exact remaining obligation

With P=A_0+Q, the first bracket below is proved coefficientwise nonnegative:
\[
a=\left(P-\sum_{s\in\mathcal F}B_sx^{3s}\right)
+\left(T+\sum_{s\in\mathcal F}B_sx^{3s}\right).
\]
The second bracket remains uncontrolled. It includes unselected cubic losses, higher monomials from the same cubic components, and mixed higher centered terms.

General first-row nonnegativity and the full catalogue nonnegativity conjunct remain unproved by this work. Existing all-index integrality retains its kernel-checked status. Both new packets contain ordinary proofs and targeted exact rational checks with independent noncontributor review; neither is a new Lean result, coefficient-range scan, or novelty claim. Root's mathematical contributions are disclosed and are not treated as independent approval.

## Controller recovery and main-owner progress

Control commit d4ec68e9b470dcc2ebb51968bb4ac47d91ce1a1e durably archives the reviewed immutable-read fallback and completed expired-w07 recovery. All 15 prepared files were read back exactly; that documentation commit left live CONTROL unchanged. Actual recovery used the unchanged original Python coordinator: separate recovery acquisition 6adecb28e113b52e82823dbe05dac4c73b2bfed2 and finish of that own live run fff167462f63bd9a7054ad07b81b1e63c147420b, each with exact readback and preserved target evidence.

The requested immediate execution returned an inline task, executed in this active turn by the delegated w07 continuation. The owner acquired worker generation seven and target generation two. Its adoption is durable at 3cf1f08e444c2da2be9bbc6d61d7cdc12556ee95; root verified the exact adoption bytes and parents. The owner reported its updated working proof and request archive at be9bbfc3aefbf6ff69193d2dc0dc5cd338de163c.

The original replay remains accepted under source 449ed3ebf58eaf5707718023031939a2887cfb79 and actual run 46390774112. That receipt is not relabelled. Clean one-proof source b91192d2a0f46937d7fd362c64c38182b3ade1ad is reachable through the adoption commit. Its independently reviewed request 8c4756b192fb9632ec9657a249bdf158d7caedd7 launched run 46409463567. At root's 11:44:19 UTC check it was queued, with no conclusion. This checkpoint claims no acceptance of the new head, canonical proof PR, or parent-problem closure. The owner retains the live target lease and awaits the actual new receipt.

The bounded w10 refresh read exact owner STATE at fa9e0cf893f81c5375528a9989f284399fe20d53. The owner now records 79 distinct checked helper statements, cumulatively. Root confirmed successful workflow metadata for its six-pair certificate, repaired eight-pair batch, and eleven-pair class-barrier batch, but did not redownload or independently re-audit their native artifacts. The earlier failed eight-pair attempt still receives zero credit. The graph parent remains unresolved.

## Repository scope and confidentiality

All project source reads and writes remain in the selected repository. Explicit file lists and verified source identities are used. Private task identifiers, prompt bodies, account data, and connection records are excluded. Existing worker schedules and enabled settings were preserved. Prompts request maximum supported reasoning effort; the interface does not expose the actual runtime effort value. These are bounded observations about this work, not an audit of unrelated repositories or systems.
