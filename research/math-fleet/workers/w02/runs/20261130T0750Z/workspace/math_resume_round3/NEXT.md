# Continue from the verified checkpoint

Work only in tharunekam/open-math-agents. Read current CONTROL and the w02 checkpoint before any mutation. Acquire w02 through the existing planner and guarded branch update; an active run owns its lane until it releases or expires. The run and target generations are independent.

## Completed and reusable

- Source e1d585000ec33e74361d9ae5f2bd62faabd5baea plus request 8627850e5c7257a87c354d81b166db699a57ccf0: 22 new finite-cover recurrence theorems and 22 full guards, accepted by run46377223843/job141707486857.
- Source 0afcdae17c39aa488a2d869c0ec219174653338b: 8 normalized-growth theorems and 8 guards, accepted by run46378174960/job141710584494.
- Both first attempts passed and were independently audited. Thirty new theorems and sixty actual reports are the correct counts. The nineteen earlier helper theorems are not new again.
- The exact finite recurrence is complete for every base chromatic number at least two. The normalized inequality is complete for every natural index at least two. These are research-helper results; no new exact catalog proof or parent closure was submitted.
- Reviewed construction costs permit full cycle permutations on a suitably selected number of cycles r=o(sqrt(k)/(log k)^(1/3)), with at most three occupied cycles per exterior host, and o(h(k)) extra vertices.
- Without permuting cycles, all independent simultaneous motions on floor(k loglog(k)/(2000 log(k))) selected cycles fit in O(h(k)/sqrt(log(k))) extra vertices.
- The supplied22-vertex witness has600 induced pentagons, no anticomplete pair, and all600 single-pentagon compressions remain five-colorable. The complete finite certificate set and independent replay are in next_minimum.

## Exact next mathematical obligation

The open task is to force chromatic number at least k+1 within an h(k)+o(h(k)) order budget for every sufficiently large k. The cost theorems do not supply this chromatic conclusion.

Either prove existence of a successful near-minimum compression uniformly in k, or construct one and the same exact-k triangle-free base F for which

    (|V(F)| - h(k)) + tau(F,k) + 1 = o(h(k)).

A minimum over base orders separate from a minimum over cover sizes is insufficient. Finite positive examples on nonminimum bases are insufficient. A density-one set of good indices is insufficient. The preserved report records these distinctions and the relevant negative results.

A potentially useful sharpened finite question is whether the complete family of all600 single-cycle probes of the supplied22-vertex graph admits any common original five-coloring. The current certificates allow different colorings; failure of one supplied labeling to extend to some probes would not decide that question. A bounded conjunction search accumulated ten probes and reached its limits on the tenth; see next_minimum/joint/JOINT_CHECKPOINT.json. It proves no incompatibility. Continue only with a material strategy or search change and an explicit resource bound. Other minimum witnesses are distinct cases.

## Reproduce the evidence without rerunning the kernel

From the root of the accompanying workspace-shaped bundle:

    python -B math_resume_round3/independent_review/audit_hosted_run.py
    python -B math_resume_round3/independent_review/audit_normalized_run.py

These replay the recorded identities, compiler exits, actual axiom reports and verification gates. They do not execute a local Lean compiler. The live compiler evidence is the immutable successful GitHub run and downloaded artifacts.

The finite graph verification scripts and their certificates are in critical, uniform and next_minimum. Preserve exact bytes of already checked Lean source and guards. Rerun a kernel job only for a changed mathematical input or a concrete remaining verification risk.
