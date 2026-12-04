# Independent review of the w19 scheduling and ordinal framework

Reviewed 2026-12-04. This review is about the explicit finite models and the exact scope of their theorems. It establishes neither a winning three-tree amalgamation construction nor an ordinal Ramsey counterexample.

## 1. The Lean turn invariant

Reviewed `lean-verifier/scratch-modules/W19TurnScheduling.lean`, source SHA256 `5c423e4fd620d9353cb95feb5832234f30dbeafc6a27f087807f0f17acd716ea`, and its successful compiler/axiom receipts. The declarations correctly prove the eight-state Boolean tournament facts with no axioms.

The convention is: `ab = true` means A is active in AB, and similarly for AC and BC. Before any pair finishes, the Python clocks map exactly to this representation by testing whether the respective clock is even. A synchronous shared event at A requires both `ab` and `ac`; B requires `not ab` and `bc`; C requires `not ac` and `not bc`. These are precisely the module's readiness definitions.

The three cut-transition definitions correctly start from a state where the named vertex is active in its two games and flip exactly the incident edges whose cut flags are true. The resulting readiness conditions, including the initial AC-only deadlock, match those transition semantics. The at-most-one-ready theorem is a tournament fact, not a theorem saying that the actual source game always has a ready event.

### Correspondence to the real game

Schipperus's source game stays on its active tree until a distinguished or final terminal. The accepted @aliuyar1234 Erdős 591 source makes this concrete in `HeightTwoGame.Weave`: ordinary left/right moves preserve the active side, and `leftCut`/`rightCut` switch it. Thus the Lean readiness invariant is a necessary condition for a construction that writes both pair-specific labels at each new shared node immediately and respects both pair histories.

The module is appropriately limited to three unfinished pair games. It has no completion state and no simulation theorem from `Weave` or the arbitrary-height game. It should not be applied directly after a tree/pair finishes. It also deliberately does not prohibit asynchronous methods that preconstruct underlying structure and defer one label; those methods would require a separate later-compatibility argument.

## 2. Static scheduling model

Reviewed `height_schedule.py` and `asymmetric_schedule.py`, respectively SHA256 `108ec759a32b9396cf5a6eb204d4ab9aee407f7c7947ec786cef600b1bc1a23d` and `9b12e1268018bec43c88007b1cb0828c5cbe64c9fa663624ff657960c1f6b7df`.

For an inside pair with c first-owner cuts and c−1 second-owner cuts, a clock has 2c−1 events. An even unfinished clock permits its first owner and an odd one its second owner. A physical owner event increments either one incident clock or both, depending on which games mark the shared leaf. Masks 1, 2, and 3 therefore cover all nonempty ways a new shared marked leaf can occur.

For each of an owner's two marked subsequences, the state tracks the maximum physical gap height since its previous mark. Closing the next mark requires this maximum to equal the corresponding prescribed adjacent LCA height. This is the correct ordered-tree identity: the height between two selected leaves is the maximum of the heights of consecutive physical-leaf gaps between them. It retains information discarded by simpler alternating-word/run-label relaxations.

Every retained event marks at least one incident game. Leaves unmarked in both games can be compressed away at this abstract level by merging their adjacent gaps using maximum. Conversely, realizing a cut-level schedule as actual legal labelled-tree histories still needs a theorem about inserting the unmarked nodes, assigning fresh numerical labels and arities, and respecting the Architect's actual responses. The Python models do not contain those histories or prove that theorem.

### Finish handling

At the end of an inside pair's cuts, its second owner must finish its plain suffix before its first owner finishes. For three inside pairs this imposes the physical finish order C, then B, then A. The code keeps a completed-cut pair pointed at its second owner until C has exhausted its cuts in both incident games. It then collapses C's remaining plain completion and returns control to A/B. Once all cut clocks finish, B and then A can finish their remaining plain suffixes. This is consistent with the intended cut-level semantics. A formal simulation should make this suffix-collapse lemma explicit, especially before reusing the unfinished-pair Lean orientation theorem.

### Why the greedy maximum gap is safe for fixed profiles

The search chooses the largest gap allowed by every currently open prescribed interval. This optimization can be justified within the finite model. Replace a chosen allowed gap g by the minimum cap of the open targets. Each open interval maximum increases, but remains at most its fixed target. If an interval closed with the target value before replacement, its new maximum still equals that target. An interval closing later also remains valid: its earlier successful maximum was already the target, and the enlarged gap is no larger than that target. Thus a successful schedule can be transformed one event at a time to use the greedy choice, without changing masks or clock order.

This argument is about fixed height profiles. It does not allow replacing a move while holding an arbitrary history-dependent Architect strategy's subsequent answers unchanged.

## 3. Pair-specific obstruction independently checked

The new certificate uses height 3 and the common first-owner profile

`X = (1, 2, 3, 2, 1)`.

The second-owner profiles in pair order AB, AC, BC are

`Y_AB = (1,1,1,1)`, `Y_AC = (2,1,1,2)`, `Y_BC = (1,1,1,1)`.

I read the independent all-gap transition checker and reran it on the then-current `pyramid-binary-obstruction.json`. It returned 1240 states and 1612 checked transitions, with the initial state included, no terminal state, and successor closure under every height choice 1, 2, or 3. Maximum cut progress is 32 while completion requires 33. The frontier agent is compacting the certificate representation; use the packet manifest's current file hash rather than treating this review's earlier serialization as the canonical artifact.

The closure argument is mathematically sound for the stated transition system: by induction, every reachable state belongs to a successor-closed set containing the initial state; therefore a missing terminal is unreachable. The certificate does not rely on the greedy-gap optimization. This remains a Python-checked finite-model result, not a Lean certificate or a result about all legal Architect strategies.

The obstruction is important because it refutes unconditional amalgamation of arbitrary pair-specific height-three profiles in this model. It does not refute amalgamation of profiles arising coherently from one winning strategy after appropriate thinning. In particular, a globally bounded cut count leaves only finitely many possible finite-height profiles; an applicable finite-profile homogenization theorem can remove the independently prescribed asymmetry. The genuinely adaptive case can have unbounded cut counts and cannot be collapsed to one finite complete profile without an additional argument.

## 4. What bounded pivot data do and do not provide

The proposed root lemma bounding the ancestor indices and prefix cut counts of a fixed kth marked leaf is useful: those statistics are finite even when the full tree shape and future quotas are unbounded. It can justify a finite-history prediction step for the selected pivot.

It is not alone a shared-tree compatibility theorem. For example, the first k leaves can have addresses `(0,0,0), …, (0,0,k−1)`. Their kth-leaf ancestor and prefix information is the same whether the next marked leaf has address `(0,0,k)`, `(0,1,0)`, or `(1,0,0)`. The required next gap heights are respectively 1, 2, and 3. This example concerns what the bounded pivot statistic records; it does not assert that two such continuations arise after an identical full strategy history.

The prior adaptive failure identifies the exact additional joint condition: two selected shared cuts on Z must have the same required LCA height in the G13 and G23 projections. Individual pivot positions do not enforce this equality. One continuation can require both cuts in one block while another requires different superblocks. For a longer common marked subsequence, corresponding joint interval maxima are needed between consecutive common cuts.

Crucial distinction: `predictFiniteHistory` observes an arbitrary full terminal history and only requires its result type to be finite. The selected cut indices and the time at which they occur need not be bounded. If the relevant two cuts are definable from that single residual game's full history, their height can be predicted directly as a finite-valued statistic, even when their indices are arbitrarily large.

The causal commitment issue is instead the definition of the selector. If the identities of the shared cuts depend on future choices in another pair game, there must first be an agreed selection rule computable from this one residual history, or a precommitted finite family of such rules. For a finite external parameter type E and a finite observation type C, apply `predictFiniteHistory` with the product color `fun history result => fun e : E => obs e history result`. This fixes the entire table E → C before e is selected. A later choice of e then reads its already-fixed entry. A useful C is `Option (Fin 3)`, carrying existence plus closing height. Already-winning residual games survive the thinning by `outcomeSubsequence`. The result fixes a tuple of observations; agreement of different entries still requires a separate compatibility proof.

This finite-selector-family principle is the useful connection to the bounded pivot code: the code can bound the external choice space while the terminal-history observation is allowed unbounded internal lookahead. An unbounded cut index by itself is not an obstruction to the prediction theorem.

Created the separate, currently unverified `W19LookaheadLimits.lean` to express the prefix limitation exactly in the root's encoding: profiles `[[k+1]]`, `[[k,0]]`, and `[[k],[0]]` have identical `nestedPivot i` for every i ≤ k, but their next heights are 1, 2, and 3. Its final statement rules out a universal next-height function of only that bounded pivot prefix on all valid profiles. It does not rule out predicting the next height from a full terminal history after finite-color refinement. Compilation is queued behind the prerequisite `W19BoundedPivot` build.

## 5. Licensed ordinal port

Created owned `lean-verifier/scratch-modules/W19OrdinalFrontier.lean` and `W19OrdinalFrontierAudit.lean`, adapting Jared Wilder's Apache-2.0 source at commit `d1674a0184cb8fa51f050a6e90c51ec3c6bff0aa`. Parent and environment agent were notified; compilation is queued with the shared runtime lock. No other agent's source was edited.

The small genuinely unconditional arithmetic core consists of:

- `indecCount` and the calculations at 0, 1, 2, 3, 4;
- principality of omega powers and uniqueness of their exponents;
- the five classes' exhaustion and pairwise exclusivity;
- membership of ω, ω², ω³, ω⁴ and finite nonprincipal exponents;
- the fact that ω³ is the least member of the exactly-three-term class.

These prove ordinal shape facts, not Ramsey verdicts. The source's name `omega_pow_three_open` has been changed to `omega_pow_three_mem_ClassD` to make the actual assertion clearer.

The port defines the term count from the coefficients of base-ω CNF. It does not yet prove a separate equivalence between `indecCount γ = 3` and an explicitly sorted sum of exactly three nonzero omega powers. That semantic interface will be needed if a later Schipperus-style theorem is stated using an explicit sum rather than the CNF count.

The port imports the canonical registered 592 module. Its `Ramsey β` is only a wrapper around upstream `OrdinalCardinalRamsey (ω ^ β) (ω ^ β) 3`, not a second relation definition. New countability transport shows `(ω ^ γ).card ≤ ℵ₀ ↔ γ.card ≤ ℵ₀` and extracts a countable γ witness for a countable ClassD instance.

The two assembly theorems expose every literature verdict as a proof argument, each restricted explicitly to countable β. They do not install axioms, define `OMA.answer`, prove any undecided verdict, or discharge the four known-region formalization obligations. Their axiom audit must be read together with their theorem signatures; a clean audit does not supply their hypotheses.

The separate accepted 591 source remains the appropriate constructive game foundation. The most direct next mathematical obligation is a finite-selector or common-frontier comparison lemma whose hypotheses make the selectors available before coupled choices, ensure causally valid histories, and yield compatible interval maxima.
