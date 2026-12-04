# W19 finite shared-tree scheduling obstruction

## Result and exact scope

The three prescribed inside pair profiles below have **no compatible schedule in the finite common-owner event model defined here**:

| Pair | First-owner adjacent LCA heights X | Second-owner adjacent LCA heights Y |
| --- | --- | --- |
| AB | 1, 2, 3, 2, 1 | 1, 1, 1, 1 |
| AC | 1, 2, 3, 2, 1 | 2, 1, 1, 2 |
| BC | 1, 2, 3, 2, 1 | 1, 1, 1, 1 |

Each first owner has six cuts, and each second owner has five cuts. In particular, the obstruction does not require a target-side height-three gap: every Y entry is at most two. Each individual pair is realizable by ordered trees. The incompatibility is simultaneous realization of all three pairs with one actual tree for each owner.

This is a counterexample to the proposed sufficient condition “common X, target gaps at most two, and separate pair realizability imply joint realizability.” It is **not** a counterexample to the uniform static conjecture, because the Y profiles differ. It is **not** a partition-relation counterexample, a winning Architect strategy, a proof of any unresolved instance of Erdos592, or a complete Lean proof. It must not be submitted as the full Erdos592 target.

## Model and necessary-condition argument

Pair order is AB, AC, BC. A state contains three pair clocks and six pending interval maxima. A pair clock starts at zero, advances once per selected cut, and ends at eleven. Before its end, an even clock permits its first owner to move; an odd clock permits its second owner. A marked leaf event belongs to one common owner and advances one or both incident clocks. It is legal only when that owner can move in both incident pair games. A leaf can be marked in one decoration and unmarked in the other.

For an owner's consecutive retained leaf events, record their least-common-ancestor height, between one and three. The first retained leaf has gap zero. For each of that owner's two marked subsequences, maintain the maximum of these gaps since its last cut. When its next cut occurs, that maximum must equal the prescribed adjacent height. Unstarted or exhausted subsequences impose no next-gap condition.

After a pair's final first-owner cut, its second owner must finish its plain suffix before the first owner resumes. C may finish only after both AC and BC reach eleven. At that point the model immediately permits their first owners' plain suffixes; AB may still have cuts left. B cannot globally finish before C. These rules retain the finish-order obstruction omitted by a plain block-word shuffle.

Every synchronous simultaneous inside play with the displayed profiles, writing both incident pair labels at each common numeric event, induces a model path: retain all marked leaf events; record the pair clocks; and replace stretches between consecutive retained leaves of one owner by their actual LCA gap. Ordered-tree LCA distances satisfy the interval-maximum identity, so the six running maxima satisfy exactly the model's cut conditions. An owner must be permitted in both games to make a shared numeric move. Deleting unmarked events does not alter pair clocks. Permitting C's plain suffix to finish immediately enlarges, rather than restricts, the model's possibilities. Thus absence of a model path is a necessary obstruction to such a synchronous shared-tree realization. An asynchronous construction that buffers or delays one incident label requires a separate simulation theorem and is not ruled out here.

No completeness theorem from this compressed model to all adaptive game plays is assumed. In particular, actual Architect decisions, header choices, and causal dependence may impose further restrictions.

## Independently checked finite certificate

`pyramid-binary-obstruction.json` contains 1,240 states. `certificate_check.py` checks that the initial state is present, no terminal state is present, and every successor of every listed state is also listed. It checks **all** legal gap heights one, two, and three, so this verification does not rely on either search solver's greedy maximum-gap optimization.

Verified receipt:

```text
status: CLOSED_WITHOUT_TERMINAL
states: 1240
transitions_checked: 1612
max_cut_progress: 32
terminal_cut_progress: 33
```

The only reachable state with 32 of the 33 required cuts is
`(11, 10, 11; 0, 0, 0, 0, 0, 0)`.
AB and BC have exhausted their cuts, while AC still needs A's last cut. A waits for B's AB suffix; B waits for C's BC suffix; C waits for A's AC cut. This diagnoses the last possible near-completion, but the entire successor-closed certificate, rather than this single state, proves nonreachability.

Run from this directory:

```sh
python3 certificate_check.py pyramid-binary-obstruction.json
```

The finite certificate is executable Python verification, not kernel-checked Lean. The parent worker separately proved the elementary three-owner turn-orientation lemmas in Lean; those lemmas do not automatically formalize this certificate or its model-to-game interpretation.

## Independent implementations and calibration

`height_schedule.py` searches common X/Y profiles and independently verifies every positive schedule by reconstructing owner subsequences and all adjacent LCA maxima. `asymmetric_schedule.py` permits pair-specific profiles. `height_schedule.cpp` is a separate C++ implementation. The closure checker is a third implementation and enumerates every possible gap value.

The exact model reproduces the previously reported Schipperus-height-four calibration: height four, six X cuts has exactly 223 rejected common profiles out of 262,144; height four, five X cuts has none among 16,384. In particular, it rejects the known calibration form X=(2,3,4,3,2), Y=(1,1,1,1). Height three, four X cuts has no rejected common profiles among 243. These checks detect several easy unsound weakenings of shared-tree compatibility; they do not prove general model completeness.

A structured asymmetric search with common X in {1,2,3}^5 and independently chosen Y profiles in {1,2}^4 found 164 rejected triples among 995,328. Every rejected triple had X=(1,2,3,2,1). The same search at five X cuts found none among 41,472. Only compact calibration summaries are required for the milestone; raw exhaustive logs and compiled binaries need not be retained.

## Relation to adaptive refinement

One deterministic Architect strategy need not produce the same profile in two games sharing a tree. Its local choices can depend on the full pair-game history, and the two opponent histories generally differ. C can therefore receive different target-side block prescriptions in AC and BC, even if its own earlier bounded pivot statistics agree. In the displayed example C's AC decoration has three bottom blocks inside one superblock, while its BC decoration has one bottom block. Fixing only superblock ancestry does not distinguish this conflict.

However, a uniformly bounded total cut count admits only finitely many complete profiles. The finite-history thinning argument used in the accepted Erdos591 infrastructure can then force a common static profile. The finite obstruction here cannot survive that uniformization as an unequal-Y example. An unbounded adaptive strategy requires causal compatibility across many possible plays, not merely one incompatible triple of prescribed finite profiles.

## Source grounding

- Accepted Erdos591 game implementation: https://github.com/lefttosolve2/open-math-agents/blob/618a8ba165fb9d0097808c5bf546444d1790f289/proofs/Erdos591.erdos_591.lean . Local audited source: `research592/Erdos591.upstream.lean`; especially `HeightTwoGame.Script`, `interleave`, `finish`, and finite-history prediction.
- Primary Schipperus source: https://users.math.cas.cz/~jech/library/schipperus/countable.tex . Local copy: `research592/source-scout/schipperus-countable.tex`.
- Prior public research notes 534989, 805042, and 903898 were retrieved by the source scout and copied with attribution to `research592/source-scout/height-three-prior-notes.md`. The height-four calibration and the existence of earlier asymmetric height-three examples are prior findings. The binary-target example and its independent all-gap closure certificate are this worker's finite-model milestone.

## Files to retain

`MILESTONE.md`, `height_schedule.py`, `asymmetric_schedule.py`, `height_schedule.cpp`, `certificate_check.py`, `pyramid-binary-obstruction.json`, `calibration-summary.json`, `verification-receipt.json`, and `milestone-sha256.json`.

No full-problem solution claim is made.
