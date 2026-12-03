# Independent exact-target review: oeis-a343387.R1.H1

**Verdict: PASS for exact arithmetic, witness completeness, source identity,
and static target/guard review.** No Lean execution or official kernel
acceptance is claimed by this review. The candidate is ready for the
unmodified official checker.

## Literal obligation and pinned source

The reduction was independently retrieved from
[the pinned reduction file](https://github.com/tharunekam/open-math-agents/blob/b93a7be5ef40895427fc122814ebf77d0d504e55/reductions/oeis-a343387.R1.lean)
and also read by its Git blob. The saved bytes reproduce blob
`9563861c5338558bef8a9c225fdb885f276fcfc4` exactly, with SHA256
`2897ed8bd9499c03913d59a6a0be6cedf5dccac8bcf57de655d3a0528a53ea84`.

The exact obligation is:

```lean
∀ n : ℕ, n ≤ 300 → ∃ x y z : ℕ,
  0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 / 2 + z ^ 4 / 8 = n
```

All variables are natural numbers. Only `y,z` must be strictly positive;
`x=0` is permitted. Division occurs after exponentiation and uses natural
floor division, separately with denominators two and eight. The finite
range includes both zero and three hundred, hence exactly 301 values.

The reduction's separate `H2` quantifies over `300 < n`. Its theorem
reconstructing the parent requires **both** H1 and H2. This candidate
addresses only the displayed finite H1.

## Exact candidate identity

| Artifact | SHA256 |
| --- | --- |
| Proof, 15,149 bytes | `c57dbc9255ef9d6ee8562e415fd8ed78a59a00c1e1b775c18d994ff757045d40` |
| Author witness JSON | `d7a7c58b6e74ebc9c11d3265c4269dfb8b5bade4345ad701985fda89ec8f0f6d` |
| Expanded literal guard, 137 bytes | `f15c25de35dc64f9b09154294d6b1d3f345cea53d85bf8514512de3b1b42cd45` |
| Independent enumeration | `0ca3f7530cb2ad2157cce2dc416535b624ef09a52f383093d2edc009984aa256` |
| Independent review checker | `6687282acdbdfd23f52227d3696986240a1578521968531f7d8aac584974c55f` |

The submission declaration is exactly
`OMA.solution : OMA.R_oeis_a343387_R1.H1`, importing
`OMAReductions.R_oeis_a343387_R1`. The intended repository path is
`proofs/oeis-a343387.R1.H1.lean`.

## Independent witness and arithmetic verification

The supplied JSON contains exactly one row for each integer from zero
through three hundred in increasing order. Every coordinate was checked
as a natural number, every `y,z` is positive, and every equality was
recomputed directly. For each quotient the checker also verifies its
Euclidean remainder: `y² = 2q+r` with `0 ≤ r < 2`, and
`z⁴ = 8q+r` with `0 ≤ r < 8`. The three integer summands add to the row's
exact value of `n`. No floating-point division is used.

The endpoint cases are especially relevant:

\[
0=0^2+\lfloor1^2/2\rfloor+\lfloor1^4/8\rfloor=0+0+0,
\]

\[
300=0^2+\lfloor1^2/2\rfloor+\lfloor7^4/8\rfloor=0+0+300.
\]

Thus positive `y,z` are preserved even at zero; the upper endpoint uses
`2401 = 8·300 + 1` for its quartic term.

The independent enumeration used a different organization from the
author's lexicographic triple enumeration. It first tabulates sums
`x² + floor(y²/2)`, then checks residuals after subtracting quartic-floor
terms in descending `z` order. It finds all 301 values with no gaps;
112 selected triples differ from the author's selections. Every one of
these independent triples was also checked arithmetically.

The complete search ranges follow from nonnegativity of all summands:

\[
x^2\le300,\qquad y^2\le601,\qquad z^4\le2407.
\]

Hence `0 ≤ x ≤ 17`, `1 ≤ y ≤ 24`, and `1 ≤ z ≤ 7`. The upper bounds
allow the remainders introduced by floor division; they do not
incorrectly replace a floor bound by an unrounded quotient bound.

## Proof and guard review

The entire candidate file was reconstructed exactly from its fixed
header and the 301 witness rows. It has one solution theorem,
`intro n hmax`, `interval_cases n`, and exactly 301 explicit witness
branches in the order zero through three hundred. Every branch ends
with `by norm_num`. There is no extra source beyond that reconstruction,
no omitted endpoint, and no inserted assumption or admitted branch.

The supplied expanded guard states the literal H1 type, including both
positivity conjuncts, both natural divisions, and `n ≤ 300`, and applies
`_root_.OMA.solution`. It was checked as an independent type statement;
this review does not claim that the guard has already been compiled.

The pinned parent statement imports Mathlib and still contains its
unproved parent placeholder. The candidate does not refer to the parent
theorem or to H2: its witnesses and arithmetic proofs are self-contained
within H1. An actual transitive-axiom report for `OMA.solution` remains
necessary to establish that no placeholder axiom enters the compiled
proof.

The supplied `LINT.json` and `LINT_BINDING.json` consistently report
successful static lint of the exact candidate at the pinned source
commit, recognizing the exact H1 step, import, theorem name, and reduction.
This reviewer inspected those records but did not rerun that lint or
treat it as a kernel verdict.

## Reproduction and acceptance boundary

Run `python3 a343387_review/verify_candidate.py` from the workspace root.
It reads the frozen candidate, witnesses, literal guard, and saved pinned
sources; it does not import or execute the author's generator.
`REVIEW.json` records the independent PASS and exact identities.

Acceptance still requires actual unmodified official-checker evidence
for this source hash: the exact target/type check, successful Lean exit,
and acceptable transitive axioms, all bound to the submitted source and
pinned runtime. Any later source change needs its own updated review
and evidence binding. No coordinator action, remote write, catalog
acceptance, H2 result, or parent-conjecture closure is claimed here.
