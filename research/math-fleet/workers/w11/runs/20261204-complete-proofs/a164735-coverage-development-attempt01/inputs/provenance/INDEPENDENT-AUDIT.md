# Independent audit of the unbounded Kaprekar coverage model

## Outcome and precise status

The noncrossing-pair model in `presburger_search.py` is mathematically complete
for the states quantified by `OMA.R_oeis_a164735_R1_H2_R1.H1`. I found no
omitted legitimate state, circular use of the desired classification, or
incorrect leading-zero restriction. The model's integer signature convention
is the negative of the canonical Lean convention; both the vector and template
set are negated consistently, so the restriction is valid. A Lean adapter must
make that sign conversion explicit.

This audit does **not** turn the reported Z3 UNSAT result into an accepted proof.
The exact Lean bridge and a kernel-replayed arithmetic refutation are still
required. The 4.543-second UNSAT report for `attempt-03-chain.smt2` is research
evidence only. Its recorded SHA256 is
`e66fa45d84eb8181e9140880b8b75e5664f3f1c196a3fc15556a04983a269a3d`.

## 1. From the registered target to a three-phase histogram cycle

The target defines a histogram `h`, its sorted-digit subtraction `output h`, and
`step h`, the histogram of the resulting natural number. Its hypotheses are
`step³ h = h`, `step h ≠ h`, and equal numerical widths for the three outputs.

The three histogram phases are distinct. For any map `T`, the equations
`T³h=h` and `Th≠h` imply `T²h≠Th` and `T²h≠h`; otherwise applying `T` once
or twice gives `Th=h`. Thus the model's three adjacent inequalities add no
extra assumption.

All three numerical outputs are nonzero. An output of zero has the empty digit
histogram, which maps to itself; a three-cycle containing it is fixed. For a
nonzero natural number, the canonical `numDigits` equals the length of
`Nat.digits`. Since each phase is the digit histogram of the preceding output,
the sum of its ten counts is the common target width `n`. This justifies the
equal-sum constraints and later recovers the target's explicit equation
`8+2*(a+b+c)=n`. The SMT file need not retain a separate variable named `n`.

These nonzero and width lemmas should be proved before transporting the target
to the arithmetic model: `numDigits 0` uses a separate convention, so silently
identifying it with the empty digit-list length would be a formal gap.

## 2. Completeness of the 45 noncrossing pair counts

Write the sorted ascending digit word as its strict outer pairs, followed by a
constant middle block. The canonical reduction already constructs this form:
`ascWord ps z c = Lo ps ++ replicate z c ++ Hi ps.reverse`, with every
`(i,j)` in `ps` satisfying `i<j<10`. Let `m(i,j)` be its multiplicity, for each
of the 45 choices `0≤i<j≤9`.

Because the entire word is sorted, the low entries of `ps` are nondecreasing
and its high entries are nonincreasing. Therefore two populated cells with
`i<k` cannot also have `j<ell`. This is precisely the model clause
`m(i,j)=0 ∨ m(k,ell)=0` for each forbidden pair of cells. Equal low or equal
high entries are correctly allowed.

If `z>0`, sortedness gives `i≤c≤j` for every populated cell. Equality is
allowed: strict pairs can consume copies of the eventual middle digit from
one side. When `z=0`, the central digit has no effect; guarding this condition
by `z>0` correctly avoids an unnecessary restriction.

Each source count is the sum of incident pair multiplicities, plus `z` if the
digit is `c`. Each strict pair contains two distinct digits, so the use of
`digit in (i,j)` contributes exactly one to each endpoint. Summing these ten
equations automatically gives `n=2*sum(m)+z`. Thus parity and the middle block
length are retained, with no hidden even-width assumption.

There is also a converse at the mathematical level. Order the populated cells
by increasing low digit and, within a row, decreasing high digit, then repeat
each by its multiplicity. The noncrossing clauses make the high digits
nonincreasing globally. The largest low digit is smaller than the smallest
high digit: take a cell in the largest low row with the smallest high endpoint;
all earlier rows must have at least that high endpoint. Together with the
central inequalities, the resulting `ascWord` is sorted and reconstructs the
given source histogram. The completeness direction from actual words is the
one needed for the coverage proof; the converse confirms that the model is not
excluding states through an unintended choice of pair ordering.

## 3. Output counts, endpoints, and full width

Set `k_d = Σ_{j-i=d} m(i,j)`, with `k_0=0`, and let `M=Σ k_d`.
Nonempty strict pairs are necessary for a nonzero output. Their gap sequence
is nonincreasing, so its outer gap is `H=max{d:k_d>0}` and inner gap is
`L=min{d:k_d>0}`. The model expresses exactly this using populated extrema
and the bounds `1≤L≤H≤9`.

The canonical column-subtraction theorem gives the output digit count

`F_i = k_i + k_(9-i) + z*[i=9] + C(H,L,i)`,

where

`C(H,L,i) = [i=10-H] - [i=9-H] + [i=L-1] - [i=L]`.

The correction adjusts the first borrowed low column and the first positive
high column. This matches the script exactly, including digits zero and nine.
All displayed subtractions in the digit indices are nonnegative under the
extrema bounds, so translating between canonical natural-number indices and
the model's integers introduces no truncated-subtraction discrepancy.

For at least two strict pairs, the most significant output digit is `H>0`.
For exactly one strict pair it is `H-1`. Hence full width is equivalent to
`M≥2 ∨ H≥2`, precisely the script's condition. A single pair of gap one loses
a leading zero, including when a nonempty middle block is present, and must
be excluded. The preceding nonzero/equal-width argument proves that exclusion
for target states; it is not a restriction guessed from the known families.

## 4. The 21 signatures and the zero-count bound

The canonical imported reduction proves `image_mem_templates`,
`periodic_templates`, and `raw_inDomain`, and proves `template_count = 21`.
These give the signature and surplus restrictions for every phase of a live
histogram cycle.

**Sign adapter:** canonical `histSignature` is
`(h_(9-i):ℤ) - h_i`, for `i=1..4`; its templates use
`C(H,L,9-i)-C(H,L,i)`. The script uses `h_i-h_(9-i)` and
`C(H,L,i)-C(H,L,9-i)`. Both are coordinatewise negatives of the canonical
objects. This is consistent, but should be an explicit equality or membership
transport in Lean. Do not blindly reuse canonical template indices.

The extra bound `h_0≤1` is independently valid, without the desired A/B/C
classification. For every sorted word, `k_9=min(h_0,h_9)`. The endpoint formula
therefore gives

`F_0=max(k_9-1,0)+[L=1] ≤ max(h_0,1)`.

If one phase of a three-cycle had at least two zero digits, applying this
inequality cyclically forces all three zero counts to be the same integer
`q≥2`. Equality then requires `k_9=q`, `H=9`, and `L=1` on every edge.
For `(H,L)=(9,1)` the entire correction vector cancels. Every output has
balanced interior digit counts, contradicting the target's unbalanced phase.
Thus every phase has zero count zero or one.

The strengthened surplus bound is also valid independently:

`F_9-F_0 = z + [H=1]-[L=9]+[H=9]-[L=1] ≥ -1`.

For `1≤L≤H≤9`, the correction in this expression is always `-1`, `0`, or `1`.
The canonical `-2` bound is weaker, so the stronger bound needs its own small
Lean proof before use in the final certificate.

## 5. Exactness of the family predicates

Under the model's nonnegative-count constraints, the three alternatives in
`known_family` are exactly the target's existential parameter families:

- A: recover `a=h_1`, `b=h_3-1`, `c=h_4-2`.
- B: recover `a=h_2-2`, `b=h_3-1`, `c=h_1`.
- C: recover `a=h_4-1`, `b=h_3-1`, `c=h_2-2`.

The lower bounds in the predicates make these natural numbers. Substitution
recovers all ten counts, including their zero entries. Conversely, each
explicit family satisfies its predicate. Summing its counts gives
`8+2*(a+b+c)`, so equal width supplies the remaining target equality.

## 6. What remains before an exact Lean solution

The required deliverable is the existing H1 theorem, not a new reduction that
merely renames the arithmetic classification. It needs three linked pieces:

1. A proved translation from a canonical live histogram into the chain model,
   including nonzero outputs, equal sums, pair multiplicities, sorted support,
   central block, endpoint corrections, and full width. Existing public
   column-word and histogram lemmas should supply most arithmetic identities.
2. A kernel-checked refutation of the precise finite Boolean combination of
   unbounded integer linear constraints. A raw Z3 result or proof object is
   not sufficient. Suitable routes include a standalone Lean arithmetic
   theorem proved with `omega` after justified finite splits, or a proved
   certificate checker whose concrete certificate is evaluated by the kernel.
   No opaque solver assertion, new axiom, `sorry`, or `native_decide` is allowed.
3. Reconstruction of natural parameters from the returned A/B/C predicate,
   using the equal-width equation, and an exact final theorem with type
   `OMA.R_oeis_a164735_R1_H2_R1.H1`.

Independent finite corroboration is preserved in
`independent_model_review.py` and its JSON output: all histograms of width at
most eight, plus 3,000 fixed-seed random histograms, totaling 46,758 cases.
It compares the overlap, noncrossing reconstruction, output-count, and
full-width formulas against direct decimal subtraction. This is useful
cross-checking, and is explicitly not the unbounded proof.
