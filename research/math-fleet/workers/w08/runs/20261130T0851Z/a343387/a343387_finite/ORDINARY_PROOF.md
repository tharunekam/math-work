# A343387 finite step: explicit arithmetic certificate

## Exact target and candidate

The candidate is **`oeis-a343387.R1.H1`**, whose required statement is:

```lean
∀ n : ℕ, n ≤ 300 → ∃ x y z : ℕ,
  0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 / 2 + z ^ 4 / 8 = n
```

The committed prerequisite is [reductions/oeis-a343387.R1.lean](https://github.com/tharunekam/open-math-agents/blob/b93a7be5ef40895427fc122814ebf77d0d504e55/reductions/oeis-a343387.R1.lean) at source commit `b93a7be5ef40895427fc122814ebf77d0d504e55`, Git blob `9563861c5338558bef8a9c225fdb885f276fcfc4`. Its local exact copy is `pinned_reduction.lean`. The parent statement is copied separately as `pinned_statement.lean`; the candidate never invokes its unproved theorem.

`proof.lean` is the submission body. Publish these exact bytes as **`proofs/oeis-a343387.R1.H1.lean`**. Its first import and sole declaration are:

```lean
import OMAReductions.R_oeis_a343387_R1

theorem OMA.solution : OMA.R_oeis_a343387_R1.H1 := by
  intro n hmax
  interval_cases n
  -- One explicit witness triple and ordinary norm_num proof for each n = 0,...,300.
```

The actual file contains every case explicitly. It has SHA-256 `c57dbc9255ef9d6ee8562e415fd8ed78a59a00c1e1b775c18d994ff757045d40` and is 15,149 bytes. The separately saved `literal_guard.lean.txt` expands the expected proposition in full for additional review; the official checker also appends its own root-qualified exact-target guard.

## Ordinary finite proof

For each of the 301 integers n from 0 through 300, `witnesses.json` gives a concrete triple `(x,y,z)` satisfying the displayed identity and y,z > 0. The table has exactly one row for each n, in increasing order, with no gaps or repeated n. Direct integer arithmetic verifies all 301 rows.

The deterministic generator searches x from 0 to 17, y from 1 to 24, and z from 1 to 7. These bounds are complete for representations with n ≤ 300: every summand is nonnegative, so x² ≤ 300, y² ≤ 601, and z⁴ ≤ 2407. This follows from floor(y²/2) ≤ 300 and floor(z⁴/8) ≤ 300. The resulting ranges are x ≤ 17, y ≤ 24, z ≤ 7. The generator selects the first triple in lexicographic order for each sum; uniqueness of the representation is neither required nor asserted.

All values are nonnegative integers. Python integer floor division by 2 and 8 therefore computes exactly the natural-number divisions in the target. The strict lower bounds for y and z are enforced by the search and independently checked for every selected row. The endpoints are included:

- n = 0 uses `(0,1,1)`, giving 0 + 0 + 0.
- n = 300 uses `(0,1,7)`, giving 0 + 0 + floor(2401/8) = 300.

Thus the finite witness table supplies the ordinary mathematical existence argument for every allowed input. The Lean candidate does not trust the Python generator: after exhaustive case splitting, it contains literal witness numerals and asks ordinary `norm_num` to produce each closed arithmetic proof. Successful kernel checking would independently certify the table through these proof terms.

## Checks completed and remaining

`generate.py` ran successfully and verified all 301 identities and both positivity conditions. `GENERATION.json` records the exact source/data hashes and states that no local Lean run occurred. `witnesses.json` has SHA-256 `d7a7c58b6e74ebc9c11d3265c4269dfb8b5bade4345ad701985fda89ec8f0f6d`.

The unmodified pinned static checker `tools/lint.py`, Git blob `914bb07844255fbc60d56444be5cb9542ddf0823`, was run against the exact candidate filename and matching relevant prerequisite/data blobs in a temporary isolated staging directory. It returned **exit 0, `ok: true`, type `step`, polarity `proof`, target `OMA.R_oeis_a343387_R1.H1`, with no errors**. `LINT.json` and `LINT_BINDING.json` preserve this result and its input identities. Only the unrelated MathOverflow archive was omitted from staging; this OEIS lookup does not consult it. The staging directory was removed after the check.

The reviewed submission requirements are the pinned same-repository `CONTRIBUTING.md`, `CONTRIBUTING_AGENTS.md`, `VERIFY.md`, `tools/lint.py`, and `tools/check.sh`. Current user scope keeps all project operations in `tharunekam/open-math-agents`; historical other-repository submission directions are not used. The finite proof form also follows the same-repository A343384 proof pattern at the pinned main commit.

**Formal status: candidate awaiting hosted official checker.** No local Lean installation or compilation was attempted, no remote reference or CONTROL state was changed, and no kernel/official acceptance is claimed here. The independent reviewer is checking the witness list, literal target, generator, and exact proof bytes separately.

This result is only H1 for n ≤ 300. It proves no assertion for n > 300 and does not close the parent conjecture.

