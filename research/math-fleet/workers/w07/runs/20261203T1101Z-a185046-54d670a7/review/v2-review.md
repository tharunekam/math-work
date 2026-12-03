# Review of the second A185046 R2 H1 candidate

The exact 517,401-byte proof has SHA-256 `4535598237ea1a2218f49ce1f3cd975b31838bd7a303688f2cd63e8b57b9cb0e`, and its manifest has SHA-256 `ab60af933876c2b0a1bdf4c9d40fca70460922f043792dd44b615f74f913f802`. I reproduced the proof byte for byte from all seven individually hashed manifest parts and the registered reduction import. The finished source review and ordinary replay found no defect. The combined official checker verdict is pending.

## Scope and arithmetic

`OMA.solution` directly proves the original `OMA.R_oeis_a185046_R2.H1` if the official checker accepts it. H1 asks for primes $p,q$ with $m+2q=p^3$ for every odd noncube natural $m$ through 5,000,001 inclusive. The original R2 author, @perturbedmuffin, reported computing the same bound. H2 remains the separate unbounded hypothesis of the reduction. The statement and R2 Git blobs are `58894b2e22681a0f95a2e265c2384c74cf9b3e5b` and `f7eea5b7f2662939a042810c8092122d6c5454df`.

- **Dense range.** The bitmask definitions, least-prime-factor soundness, trial divisor coverage and cube enumeration give the same propositions as in the first candidate. The trial list includes every prime through 7,976, which covers square roots of every dense $q$. All 77 closed dense certificates use the appropriate absolute block start and the 77 corresponding dispatcher leaves. A separate Eratosthenes sieve reproduced every in-range dense bit. There are 76 full blocks of 32,768 and a last block of 9,633. Replacing the declaration keywords in the two dense facts files yielded identical text.
- **Sparse range.** The prime dictionary now proves primality, oddness and the bounds $509\leq p\leq12{,}097$ once at each of its 409 positions. Under the uniform lemma's own bound $k<1221$, the padded index $i=2048k+(w\bmod2048)$ gives $m=2i+1\leq5{,}001{,}215$. Even the smallest $p^3$ is 131,872,229. Thus natural subtraction gives the usual positive difference, and oddness makes division by 2 exact. The largest $p^3$ is 1,770,243,636,673, so the strict upper bound on $q$ also holds. The two-tier GCD proof continues to certify $q$-primality separately. Each actual embedded rank was already below 409, and all 409 ranks occur.
- **Independent certificate replay.** All 100,661 decoded sparse witnesses passed separate primality and equality checks. Recomputed their products and wheel-section conditions across all 1,221 subblocks and all 64 sections, including four lower-tier divisibilities. The Lean source covers these using 153 sparse check groups and 64 individual section checks. The 2,399,269 dense indices include 14 of the 85 cubes. The disjoint sparse data brings coverage to all 2,499,916 noncubes. All 2,500,001 odd indices are accounted for. The endpoint has $p=823$ and $q=276{,}220{,}883$.
- **Source integrity.** Inspection found no admissions, new axioms, native decisions, unsafe declarations, metaprogramming or references to the unbounded conjecture. The exact arithmetic is kernel-reduced by `decide +kernel`. The only source-level options set numeric recursion and heartbeat bounds.

The repeatable audit is in `independent_v2.py` and its per-block output in `v2-independent-replay.json`. It uses the independent Eratosthenes sieve and decoding library from `independent_replay.py`. To reproduce, pass the proof path and its full SHA-256 to the V2 script.

## Scheduling

The proposed source layout uses a separate private, noncomputable proof definition for each expensive closed certificate. Its equality and proof by `decide +kernel` retain their original mathematical meaning.

I checked the installed Lean 4.33.1 sources. The shell's `defaultNumThreads` selects hardware concurrency on a multithreaded build (`Lean/Shell.lean`, line 220). The official checker invokes `lake env lean --json` without a job-count argument, and the CLI frontend enables asynchronous elaboration by default (`Lean/Elab/Frontend.lean`, line 292). The definition elaborator checks `view.kind.isTheorem` before choosing the asynchronous theorem path (`Lean/Elab/MutualDef.lean`, line 1237). An ordinary `def` with proposition type takes the synchronous elaboration path. In that path Lean elaborates the body and synthesizes its tactical metavariables.

The kernel variant of `decide` explicitly disables asynchronous checking around its auxiliary lemma, then returns a reference to that checked lemma (`Lean/Elab/Tactic/Decide.lean`, lines 105–118). For a closed certificate directly inside such a definition, this serializes its expensive reduction against subsequent certificate definitions. Lightweight declarations may still run asynchronously. No checker modification or trust setting is needed. Peak memory and runtime on the combined submission require measurement.

The first candidate's official log contained no diagnostic identifying a cause. The source-level scheduling change follows from the pinned implementation and does not establish why the earlier process failed.

## Checker evidence

The complete V2 sparse component, including its dictionary, 153 subblock groups and 64 wheel sections, passed under the default Lean thread configuration. The recorded pilot source has SHA-256 `58826c545cd4485be835c6d91e348334ede5e68604b2b77afe24776b013cea5f`. Its nonblank source lines match the production sparse part after removing imports and diagnostic commands. The kernel attributed only `propext`, `Classical.choice` and `Quot.sound` to `A185GCD.sound`. The resource receipt records exit 0, 95.00 seconds elapsed and 1,729,316 KiB peak RSS.

Official run `20261203T121338Z` was opened for the exact combined proof. Final verdict pending.
