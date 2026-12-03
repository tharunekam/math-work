# w07 replay failure: four source-only elaboration repairs

## Outcome and boundary

The actual official checker rejected the first R47.H1 replay attempt
because the submitted proof did not compile. Four diagnostics identify
one underconstrained supremum application and three unnecessary uses
of omega. The accompanying patch makes four proof-body substitutions.
It is an **uncompiled repair candidate**, not an accepted proof.

The w07 head was reread before deeper work and immediately before
freezing the patch. At the latter read, 2026-11-30 08:49:50 UTC,
it remained 11dec362884d80afbd57e16b940a7032f415210a; no owner
repair had yet been published there. Recheck that head before
application to avoid duplicating an owner's newer repair.

No owner branch, main branch, workflow, guard, or official checker
was modified. No CI was launched. The previously merged modular
parity lemma in PR55 is unaffected. The new replay H1 and its parent
remain unaccepted by this failed attempt.

## Exact actual evidence

- Failed run:
  [46382073872](https://github.com/tharunekam/open-math-agents/actions/runs/46382073872).
- Failed job: 141723317136; completion at 08:39:50 UTC.
- Submitted source commit:
  [2d4dfef81a3bc2e9c390f38cfac162f1219aac80](https://github.com/tharunekam/open-math-agents/commit/2d4dfef81a3bc2e9c390f38cfac162f1219aac80).
- Source path:
  proofs/Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H1.lean.
- Source bytes: 8128; SHA256
  c9ce81b881fcdf93bc31b14c0e5eb9eef86ae6d61d00e907ac3f9e34c061718d;
  Git blob c167ebeab306d12d3fe88a58c8671a7fe8a79e9a.
- Actual artifact: 15359761747, 27182 bytes; ZIP SHA256
  d3f9710ea839260168f92285b72eed4393ab26775bf883c6a2a2169cdaf4b987.
- Exact proof log SHA256:
  8664c0a47b4540000041ac24279c04437d9cbf553cc23ad81328767879e02292.
- Official verdict SHA256:
  3b27155aeef3449c8c92ef071d9eb2e96f5f68ce082cef71885bf5bf59514aa0.

The fetched immutable repository source and the artifact's source
have the same bytes. The log contains a tainted OMA.solution axiom
report including sorryAx, so that report is not evidence of acceptance.
The complete failed ZIP and selected original files are retained locally.

## 1. Supremum codomain, source line 88

Before:

    exact Finset.le_sup hqfilter

After:

    exact Finset.le_sup (f := fun p : ℕ => p) hqfilter

The actual diagnostic is a stuck OrderBot metavariable. The function
under the supremum in pivot is the identity on natural numbers.
Giving that function its explicit Nat-to-Nat type fixes the intended
codomain at this application. The membership fact and the resulting
inequality are unchanged. No order assumption or lemma is added.

## 2. Natural quotient zero, source line 155

Before:

    have hz : x / q = 0 := by omega

After:

    have hz : x / q = 0 := Nat.eq_zero_of_not_pos h

This occurs under the contradiction assumption
h : ¬ 0 < x / q. The desired equality is the direct natural-number
consequence of that assumption. In the failed omega invocation,
the quotient was represented by an unconstrained integer-division
atom; its printed constraints admitted a negative value. The direct
Nat lemma avoids that arithmetic encoding entirely.

The subsequent exact cancellation
Nat.mul_div_cancel' hdiv and the contradiction with x>0 are
unchanged. Neither divisibility nor positivity is weakened.

## 3. Empty erased support, source line 166

Before:

    hend 0 (by omega)

After:

    hend 0 hc.le

Here hc : U.card = 0 and U is the local abbreviation T.erase q.
The induction hypothesis requests (T.erase q).card ≤ 0.
The equality gives that inequality directly; definitional unfolding
identifies its support with U. The failed omega invocation had
retained the erased-cardinality atom without using this exact
local equality. The iterate-zero simplification is unchanged.

## 4. Nonempty erased support, source line 169

Before:

    hbefore 0 (by omega)

After:

    hbefore 0 (Nat.pos_of_ne_zero hc)

In this branch hc : U.card ≠ 0. The induction hypothesis needs
0 < (T.erase q).card, which is exactly Nat.pos_of_ne_zero hc
after the same definitional identification. No new lower bound
or finiteness premise is introduced.

## Patch identity and limits

The candidate has 8176 bytes, SHA256
ab2bb4cb98b9e7388f2230ef9fdb80aa74775e20b1e0a88ad71319b89908991a,
Git blob a53f23b2a8ce70db4646e2fd8c19fbc7a2df86ea.
The patch SHA256 is
39790a28ccde4cba0e2502b60db98c0f06ff498008ef036b7838da7edd2c416b.

Only the four displayed lines change. The line count, imports,
definitions, lemma statements, public theorem statements, and complete
OMA.solution suffix are unchanged. No guard or verifier change is
proposed. The patch preserves the author's mathematical argument.

The candidate has not been compiled or independently approved.
The owner's fresh ordinary verification workflow must establish
compilation, the exact root statement, allowed axioms, and acceptance.
This packet is a concrete diagnosis and minimal suggestion based on
the exact submitted source and actual failed log; it is not a substitute
for that native evidence.
