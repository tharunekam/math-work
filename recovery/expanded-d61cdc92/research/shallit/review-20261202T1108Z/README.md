# Shallit Hankel research: complementary verification packet

Prepared on 2026-12-02. This packet records independent reviews and newly
kernel-checked proof components. It is **not a solution of the cash-prize
problem**, a canonical submission, or an award record.

## Target and ownership

The target is Jeffrey Shallit's BCTCS 2014 Problem 9: for the fixed point
beginning with 1 of `1 -> 12`, `2 -> 23`, `3 -> 14`, `4 -> 32`, determine
whether every integer matrix `(a[k+i+j])_(0<=i,j<n)` has nonzero determinant,
for every `k >= 0` and `n >= 1`. One exactly certified singular matrix would
refute the full assertion; a positive proof must cover every shift and order.

Primary source: https://cs.uwaterloo.ca/~shallit/Talks/bc4.pdf, slides 32/35.
The published offer is GBP 50, not an awarded prize. Source PDF SHA256:
`42ad33c99e9584ffe806b0fc3963a169de5254548f82edae3e759ee4a3653c35`.

The original research owners retain their mathematical and publication lanes.
This packet was prepared as complementary independent review. No original
owner file, shared registry, branch, pull request, or external message was
changed by this work. The root made one unsuccessful read of CONTROL, which
returned HTTP 429; after reading the newer coordinator receipt, all GitHub
traffic remained paused through 2026-12-02T11:45:00Z or a later service deadline.

## Completed work

### Independently reviewed infinite arguments

- `joint/joint-induction-audit.md` checks the vector descent, both parent
  windows including origin zero, degree reduction, common-period argument,
  recurrence propagation, and alternating-term removal. The infinite step
  passes **conditional on its explicitly listed finite and overlap inputs**.
- `structured/structured-filter-audit.md` checks the restricted exclusion for
  `Q(x)=D(x^4)U(x)` with `deg U <= 3`. It supplies the missing common-period
  argument, exact interval endpoints, and a sufficient cutoff `d >= 63`.
  It does not assert that arbitrary scalar kernels have this factorization.
- `algebra/mahler_review.md` gives a complete independent proof of rational
  independence of the four indicator series, including shifted versions and
  the affine-coding consequence. The finite terminal determinant is exactly 1.
  The infinite argument has not been formalized in Lean here.

### Lean kernel checks

| File | Proven scope | Result |
|---|---|---|
| `algebra/DescentAuditInt.lean` | Four generic integer descent identities and the two-parent-row implication | Exit 0; axioms only `propext`, `Quot.sound` |
| `algebra/StructuredIndexAudit.lean` | Six quantified arithmetic bounds for alignment, parent rows, period size, residual degree and number of zeroes | Exit 0; axioms only `propext`, `Classical.choice`, `Quot.sound` |

Both files use pinned Lean 4.33.1, commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with read-only dependencies. They
import `Std.Tactic`, not an altered conjecture. Their exact source hashes,
compiler results and axiom output are recorded in the adjacent receipts/logs.
There is no `sorry`, `native_decide`, or custom axiom in either checked source.

The rational-profile draft `algebra/DescentAudit.lean` is separately labelled
**unverified**: its Mathlib import attempt timed out before diagnostics.
`algebra/descent-receipt.json` is that timeout receipt, not a successful check.
The successfully checked integer file has its own unambiguous receipt.

The bounded runtime investigation in `runtime/` observed continuing progress
through the Mathlib import closure, substantial file reads and zero writes.
Its timeout is not a proof rejection. No shared compiler or cache was rebuilt
or modified to obtain the successful component checks.

### Independent finite period replay

`structured/near-period-base-audit.md` and its replay verify the required
deficiency-five base for periods 16 through 31. The complete legal-pair
enumeration finds only period 16, with six roots that are rotations of
`mu^4(2)`. The replay matches all original log rows exactly. The complete
even/odd length-four factor sets are disjoint. This closes that particular
finite assumption; other dependencies of the structured argument remain
listed in the review.

### Submission-readiness audit

`submission/review.md` and `static-audit.json` identify the precise remaining
publication gates in the inspected repository snapshot. In particular:

- The current research `Definitions.lean` has changed since its older compile
  and hash receipts. The older receipt does not certify the added lemmas.
- Research and official statement namespaces contain distinct inductive
  letter types. An eventual solution must use the canonical definitions or
  supply an explicit bridge.
- An unregistered problem still requires the community-proposal process.
  Its reviewed local defaults include three qualifying current-head approvals
  and 48 hours; this packet is not those approvals.
- A genuine top-level counterexample is an eligible proof route in the local
  checker snapshot. Modular zero alone is insufficient.
- Canonical acceptance, source/newness confirmation, and sponsor recognition
  are distinct. Current rules must be refreshed by the assigned coordinator
  after the GitHub hold before any publication.

## What is still missing

The main unresolved mathematical step is an argument for arbitrary scalar
kernel support, or an exact counterexample. Rational independence excludes
an identically zero rational relation but does not establish the needed sharp
finite vanishing-order bound. The structured-filter proof covers only its
displayed factorization class.

For the **full problem**, the stages remain:

| Stage | Status |
|---|---|
| Research | Active under the original owners |
| Complete solution or refutation | Not established |
| Full-target Lean kernel check | Not established |
| Full-target official checker | Not established |
| Submitted full solution | Not established |
| Canonical acceptance | Not established |
| GBP 50 prize recognition | Not established |

The new component checks above must not be substituted for any full-target
stage. No auxiliary-result PR was created.

## Reproduction and handoff

Read the individual reports before rerunning anything. The finite replay is
portable with its bundled source snapshots. The Lean runner records the
specific already-installed pinned runtime/cache locations; a different
environment needs the same pins installed through the project's normal
runtime protocol. It does not download or modify dependencies.

Before resuming exclusive research or publishing, read the original current
`SESSION.json`, live agent activity, latest coordinator receipt, fresh
`OPERATING_PROTOCOL.md`, `CURRENT_USER_SCOPE.md` and CONTROL. Preserve original
ownership and use the fenced CAS/readback protocol for shared writes. Do not
infer abandonment from this packet, an expired lease, or an inaccessible tool.
