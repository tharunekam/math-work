# Current native source

The current source is 4e4fb0ea713d70d7918cd3e66cf25bb310aec112, with 228 modules and 599 named axiom audits. It incorporates all eight reported foundational repairs and the complete registered geometric-support construction.

The exact pinned linter source Mathlib/Tactic/Linter/HaveILetI.lean rejects both haveI and letI tactics whenever the proof goal is a proposition. The first letI-to-haveI repair retained that issue. Current tactic proofs use ordinary have and let, which register local instances in Lean 4. Statement-level term bindings retain their original form.

The complete source closure is staged before compilation. Every source requires warnings-as-errors acceptance and an approved-axiom audit. Any diagnostic retry remains separate from strict acceptance and its dependency status.

All listed earlier jobs require a fresh queued status, matching branch, and matching recorded head before cancellation. Existing completed receipts and source commits remain available.
