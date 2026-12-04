# Exact force383 target: initial decomposition

Status: IN_PROGRESS; one explicit sorry in proof.lean; no Lean check or acceptance claimed.

Canonical base: f9ea568c5c40573e7a550f4486500563deba3bc2
Target: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H2
Exact prerequisite: reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.lean
Canonical prerequisite blob: 05d77cacddf7900a8e02bbb00710f121fd364e36
Canonical SHA256 (3490 CRLF bytes): dad68cdeaeaaa27fed7dc6cb4726f74f7b1e67386026bc262d2dff08139672c1
The archived readable prerequisite uses normalized LF; it is not substituted for canonical checker bytes.

## Exact scope

Prove OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H2, preserving all hypotheses. This proves only this registered reduction step; it does not solve the original Erdos1052 conjecture or establish a prize claim.

## Decomposition

1. From the product identity, any prime divisor q of r+1 for r in R divides 2*1062153 or some support prime. For q below199, use the support lower bounds and the known127 exception.
2. Exclude199 via5 dividing200. Enumerate prime r in [199,414): finite divisibility leaves only281 and383. The candidate397 is excluded using199 dividing398.
3. Prove the global forcing argument: exclude281 and show383 is present. This remains open in this checkpoint; finite exclusions alone do not do it.
4. Assemble the exact H2 theorem and verify with the unchanged canonical checker at the exact Lean and Mathlib pins.

Arithmetic observations (not yet Lean-checked): 1062153=3^6*31*47. Removing127 gives constant134893431 and power p-27. The successor281+1=2*3*47 is locally allowed, so an argument based only on forbidden small divisors cannot exclude281. Successor383+1=3*2^7. Because every odd divisor q of r+1 is smaller than r, the remaining odd-factor resources form increasing finite chains; an explicit global bound or exhaustive certificate is required.

## Parallel tasks

- Mathematical forcing383/excluding281 and counterexample search.
- Lean-friendly forbidden-divisor lemma and finite table.
- Separate research-only Lean probes, followed by the strict final official-check packet.

## Claim race check

Claim c6140871e985a2218c589c2d353f7d1b7e124d0b was read back from remote. Other branches changed during the claim window: w13 retains Erdos647; w15 claims Erdos104; w22 remains SELECTING with no target; w23 remains PHASE1_AUDIT with no target. No competing exact claim was observed.

## Verified helper milestone

Pinned Lean4.33.1, commit819816b2e0a3bf405af45ae5c7af2491d8f5bee6, compiled both independent Mathlib helper proofs with exit0 in Actions47283390928, evidencea5b7e0d80b9af53bb033dc4f67e57c549074863a. The axiom reports for small_member_candidates and gap_after_383 contain only propext, Classical.choice, Quot.sound. The exact H2 target still has one unproved membership obligation and is not officially checked.

An exact rational search closed the no281/no383 branch under the proposed terminal-cap model:4384states, maximumdepth22. A separate281 search is ongoing. This is computational research evidence; the model's completeness, composite exclusions, and numeric certificate still require Lean proofs before it can settle the target.
