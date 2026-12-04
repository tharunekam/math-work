# Justin Sun Prize: selection and priority audit

This is a research handoff, not a mathematical solution, Lean-verification receipt,
prize application, or evidence of acceptance. It preserves the selection audit for
the ongoing request to make a genuine new complete contribution.

## Verified selection facts

The public awards repository at `f6ef7124a8569d2549c2614c6cf64e8da9b32d5e`
contains 1,072 entries. Of these, 102 legacy entries have `Eligible to claim = Yes`.
There are exactly 96 `Solver claim status = Unclaimed` rows and 96 `Lean claim
status = Unclaimed` rows; 92 are unclaimed in both categories. All 102 eligible
entries are recorded as solved with an existing or reported formalization.

The word `Unclaimed` does not assert originality is available to a new entrant.
It remains in the index while a candidate is reviewed. New submissions must
respect earlier complete work and its authorship. The 96 unclaimed entries for
each role are different sets with 92 entries in common; neither filter supplies
an established first-contribution opportunity merely by its values. A specific
defect in earlier work would need independent evidence.

The user approved expanding to a genuinely unfinished catalog problem or a first
complete formalization. The expanded screen below used that authorization.
The 102-entry audit is a source and priority screen; it is not independent kernel
verification of the linked third-party formalizations.

## Files

- `eligible/README.md`: findings and carefully qualified follow-up cases.
- `eligible/eligible.json`: all 102 detailed records and evidence links.
- `eligible/build_audit.py`: deterministic extraction from the pinned Git object.
- `rules/RULES.md` and `rules/SOURCES.md`: distinct legacy and MathDB routes.
- `coordination.json`: the first guarded ownership attempt and observed overlap.
- `expanded/`: the 292-row Solved/Lean No screen, fixed PR-ref snapshot,
  replay script, and detailed early/middle/late-catalog source audits.
- `candidates/`: precise scopes and existing-work exclusions for open problems.
- `coordination-latest.json`: the later w04 overlap receipt and live worker
  snapshot. It records no ownership transfer.
- `REVIEW.md`: independent review of the audit's claims and limitations.

## Expanded result

The pinned catalog has 292 legacy rows marked Solved with Lean proof No. This
screen excludes the 628 Open/Lean No legacy rows and the 50 MathDB pilot entries;
selected open records were examined separately. A fixed snapshot
of 5,111 prize PR heads, representing 5,077 distinct commits, mentions 289 of those
identifiers in tip subjects. The three without such a mention are JSP-001058,
JSP-001067 and JSP-001070. The catalog describes partial formalizations and
pending mathematical review for their very substantial remaining scopes.

These counts are an overlap screen, not a proof that 289 problems have already
been correctly formalized. A PR title can describe a partial result, cite a wrong
Erdos number, or accompany an incorrect proof. The reports therefore distinguish
tip mentions from inspected theorem statements and from independent compiler
verification. No third-party kernel replay was performed in this session.

The source inspections found several real scope gaps, but no completed new
argument bridging them. They also rejected attractive finite examples whose
original problems require infinitely many examples or an asymptotic estimate.

Three possible finite-witness investigations remain documented, without any
claim that a witness exists or will be easy to find:

| Target | Exact sufficient new result | Default worker |
| --- | --- | --- |
| JSP-000550 / Erdos 677 | Two disjoint positive integer intervals of the same positive length with equal least common multiples. Different lengths do not qualify. | w02 |
| JSP-000801 / Erdos 963 | Sixteen distinct positive numbers with no dissociated five-element subset would refute the explicit logarithmic-bound conjecture after adjoining their negatives. Original broader estimation scope still needs submission review. | w02 |
| JSP-000150 / Erdos 151 | An n-vertex graph whose every k-vertex subset contains a maximal clique of size at least two, together with a proof that every n-vertex triangle-free graph has an independent k-set. Prior authors already claim all n up to 39, so a small graph search would overlap. | w04 |

No target in this table has been acquired by this session. These are handoff
leads, not checked solutions, external claims, or promises of a cash award.

## Fleet isolation

The fleet guide and live control were read. A guarded attempt to acquire the
previously expired w05 worker returned `busy`: another Justin-focused run had
legitimately acquired generation 16 first. No control update or competing target
claim was made. This handoff uses a separate branch and leaves that worker's state,
proofs and ownership unchanged. Proof development requires an available worker and
an exact-target lease after priority screening. No active worker was displaced.

A subsequent w04 acquisition, prepared and verified against control commit
`b262549389c33a2fc74c035875174c625362e2c0` at
`2026-12-04T00:12:36.139248Z`, also returned `busy`. Another session had acquired
generation 12 at `00:11:27.700753Z`, with expiry `01:41:27.700753Z`.
The same snapshot showed active leases on all ten workers. Under the current
`OPERATING_PROTOCOL.md` an overlapping trigger records a skip and preserves a
handoff instead of starting competing proof development. No CAS write was
attempted on this busy proposal. The exact action, outcome, confirmation and
verification are in `coordination-latest.json`.

The current separate Justin run owns JSP-000899; this audit did not develop that
target. A successor should refresh the control branch, acquire a valid worker
lease, recheck exact-target priority and ownership, and then take the target
before proof development. Expiry times in this report are historical evidence,
not permission to assume a lease is currently free.

## Prize submission boundary

For a legacy contribution the proof belongs in its original external repository,
with an immutable source commit, exact statement, attribution and reproducible
Lean checks. The submission PR updates the matching catalog record in
`TheJustinSunPrize/awards`; it is not an Open Math Agents batch proof PR. MathDB
pilot contributions follow their confirmed MathDB pages instead. Candidate public
review, award decision and payment remain separate from a successful proof check
or merged PR. The sources in `rules/` document these conditions.

No prize claim has been filed, no new full theorem has been verified, and no new
upstream mathematical acceptance is claimed by this audit.
