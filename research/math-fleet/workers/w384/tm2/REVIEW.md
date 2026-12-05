# Sequential composition of polynomial-time stack machines

The registered step asks whether a machine for $h$ on bit strings and a machine for $f$ with output encoding $e_\beta$ give a machine for $f\circ h$ with the same output encoding. The general machine construction and its Lean proof are due to Szymon Toruńczyk and GPT. Chenran818 identified this result in the parent reduction. [Original library](https://github.com/szymtor/compositional-polytime/tree/7fadbfd005b359a66ccc1165b2d1becddb2906b8) · [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/181759)

The construction bounds the encoded intermediate and final outputs by polynomials $s_h$ and $s_f$. It then executes two calls on a single caller stack. On an input of length $n$, the input and both replies have length at most $n+s_h(n)+s_f(s_h(n))$. The source program takes two instructions. The compiler's substitution theorem therefore supplies a finite machine and a polynomial running-time bound. The linked machine accounts for argument transfer, reply transfer and cleanup. The original code credits its single-transition push-count argument to `Lax759944Proofs.TMToRam.Safety` at `134e398cef46599371df99f10c9007bc34ba3868`.

## Reproducing the adaptation

Run these commands in an empty directory containing the adjacent `assemble.py`.

```sh
git init --bare library.git
git --git-dir=library.git fetch --depth=1 https://github.com/szymtor/compositional-polytime.git 7fadbfd005b359a66ccc1165b2d1becddb2906b8
python3 assemble.py
sha256sum packet/proofs/*.lean
```

The expected SHA-256 at the first checker run is `385c4f520eedc286f5b036ad5267030f3b98a0c6f19c2d92971e95effebdc23d`. The generated file is 62,004 bytes. The adjacent attribution manifest records all 18 original module blobs. The emitted third-party license is Apache-2.0.

## Independent source review

On December 5, 2026, an independent reviewer compared the source with the parent reduction at canonical commit `8a3d25753eecac0d55fc64aa70c99d0f16ed6ce2`, reduction blob `bb49371d901ca9f38e503323623f46795602c01b`. The shared alphabet, domain, output encoding and order of composition agree with the registered H3. The original library's `Polytime` unfolds to the required `Nonempty (Turing.TM2ComputableInPolyTime ...)`.

The reviewer verified the original Git blob for each of the 18 modules. Seventeen modules retain their declarations after combining imports and removing the original elaborator option. The eighteenth contributes its `ioStore` definition. The original interface files supplied five axiom declarations. The implementation bodies prove the necessary results, and the submitted file omits the five interface declarations.

The exact source passed canonical lint. The reviewer also checked the official axiom-audit marker and verdict format against checker blob `86418813a1ec40ac6f59c89920c7201c5788af1a`. The checker job tests the clean tree, exact target and theorem, command exits, Lean version, package pins and allowed axioms. Source review was complete while the Lean job was queued. [Immutable input](https://github.com/tharunekam/math-work/commit/2b67a1421a79d67a54045ce777db95e361d5b3ba) · [Official checker run](https://github.com/tharunekam/math-work/actions/runs/47526733207)

## Lean 4.33.1 compatibility revision

The first stock checker rejected the source. Its raw diagnostic archive has SHA-256 `09f54c3acc270333286a6a4a9669b7af0712b518ca56a24af3ad5de4d66c1532`. The adjacent patch adapts dependent stack updates, output alphabet transports and finite label enumeration to this version of Lean. It also resolves the warnings recorded by that checker. The machine definitions and composition statement retain their original attribution. To reproduce the candidate from the upstream assembly, run the first assembly above, then run `cd packet && git apply ../lean-4.33.1.patch`. The current file contains 63500 bytes and has SHA-256 `1bec91e5b75df4e165c6dc6b054769c3da22e279a99ff2373f956cadf03d85de`. The new candidate awaits an independent complete kernel receipt.

## Dependent-stack diagnostics

The second source package at ab99f33ffc2ac997afd68a4562d2a28dd4ceb46b triggered run 47535837398. While it queued, standalone native Lean 4.33.1 diagnostics exposed additional proof-transport goals at the source and destination stacks. The third source revision substitutes equalities before simplifying both dependent functions and their updates. The adjacent native diagnostics verify the four stack equalities from the call interface, both simulation transfer lemmas, and the underlying typed update operations. The complete composition theorem is checked separately.

## Boundary stack equations

Run 47539434642 elaborated the simulation transfer lemmas and reported two errors in the call module. Each error compared two dependent matches at a variable tape index. The new proof passes through the base stack and splits the tape index to reduce both matches. The remaining diagnostics concerned unused tactics and section variables. The cumulative compatibility patch reproduces the complete revised proof from the original library assembly.
