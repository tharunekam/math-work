# Ordered triple signs with two chain bounds and two endpoint conditions

Write a sign on each increasing triple of an ordered set. An increasing chain of sign s has sign s on every consecutive triple. Impose four conditions.

1. There is no positive chain of length five.
2. There is no negative chain of length six.
3. A positive four-chain and a negative four-chain cannot have the same first and last labels.
4. A positive three-chain and a negative five-chain cannot have the same first and last labels.

These are conditions on arbitrary signs. Interior labels of two chains may coincide.

## Exact maximum with unrestricted triple signs

Fifteen is the largest number of labels that can satisfy all four conditions. Every sixteen-label table has a forbidden chain or a forbidden pair of chains with the same endpoints. Restriction to any sixteen labels proves the upper bound for larger tables. The fifteen-label witnesses below attain it.

The length-14 adjacent-sign words avoiding three consecutive positive signs and four consecutive negative signs number 2,970. Reversal gives 1,503 representatives. For each representative the search produced a contradiction. The independent reverse unit propagation checker verified the traces with 317,089,827 propagations. There were 774,364 conflicts, 1,037,495 branch decisions and 13,324,807 learned literals across the traces. Run `node verify.mjs sixteen` to regenerate and check the full computation.

## Sixteen labels with the specified central signs

If 678 and 679 are positive and 689 and 789 negative, no such table exists on 16 labels. The four conditions suffice without any packet assumption. The independent RUP checker accepted all 990 cases, using 100,887,681 unit propagations to check 247,089 conflicts. There were 335,876 branch decisions. Both the configuration at 15 labels and the examples below show why the distinction between sizes matters.

## Complete adjacent-sign census on fifteen labels

The four conditions allow 1,701 of the 1,712 adjacent-sign words with no run of three positive signs and no run of four negative signs. Here no central signs are fixed. Bit i of the integer word is the sign of the triple (i,i+1,i+2), with positive encoded as one. The eleven excluded words are

```text
616 712 721 728 787 792 872 4456 4491 6424 6705
```

Reversal sends a table to another admissible table by reading its labels in descending order, retaining each triple's sign. Each chain reverses, keeping all consecutive-triple signs, and coincident endpoints remain coincident. Thus the 1,712 words give 879 reversal representatives. For the 873 feasible representatives `fifteen.json` contains a literal 455-bit witness. The six infeasible representatives have independent RUP verification with 13 conflicts and 3,913 checking propagations in total. The verifier reads every feasible table, checks the specified word, and enumerates all monochromatic chains and common endpoints directly.

## Independence and the size-fifteen witness family

`extremal-examples.mjs` gives four length-16 tables violating exactly one of the four conditions. Each even obeys the original central signs and every original one-change packet rule. Omitting condition 1 gives 2,381 positive five-chains. Omitting condition 2 gives 3,913 negative six-chains. Omitting condition 3 gives 29 forbidden pairs, and omitting condition 4 gives 68 forbidden pairs.

On fifteen labels a supplied 70-dimensional Boolean subcube satisfies all four conditions, giving at least 2^70 different tables. Every one of the 85,085 direct prohibition clauses has a true literal among the fixed coordinates. Three quadruples have a fixed nonmonotone packet in every table in this family. Another supplied table has 149 nonmonotone packets.

## Extensions of one fourteen-label table

For the 14-label table from [FourteenLabels.md](../mixed-two-step/FourteenLabels.md), exactly 17,880,768,512 top-label extensions satisfy the four conditions. Imposing the one-change packet rule reduces that count to 744. To see the correspondence, let a pair be marked when its triple with the new maximum is positive. Negative five-chain terminal pairs must be marked, and positive four-chain terminal pairs must be unmarked. Endpoint separation imposes the two mixed-edge implications. A new positive four-chain and negative four-chain with the same start would give a marked positive three-chain terminus and an unmarked negative three-chain terminus. For positive three versus negative five the analogous old chains have lengths two and four. All old chains already obey the four conditions. When packet consistency is required, on an old positive triple the forced implications run from its last pair through its outer pair to its first pair; for an old negative triple those implications reverse.

The positive set is consequently an upward-closed set in the corresponding pair graph. The first recurrence removes the full upward cone when a pair is included, or its full downward cone when it is excluded. The second computes the coefficients of the generating polynomial by the number of included pairs using a different pivot order and arbitrary-precision arithmetic. Counts agree in both versions. Without packet consistency, the number of marked pairs ranges from 15 to 74.

## Encoding and reproduction

`formula.mjs` assigns an atom to each triple sign. Additional atoms U(a,c,d) and V(a,c,d) record whether a positive or negative four-chain starts at a and ends with c,d. Z(a,d,e) records a negative five-chain. A binary atom for each pair (a,d) distinguishes positive and negative four-chain endpoints. Consecutive chain signs force the corresponding flags. An extra same-sign triple either forces the next flag or rules out a forbidden long chain. A negative five-chain flag forbids all positive triples joining its endpoints. Every table satisfying the four conditions extends to this CNF by assigning flags their actual chain-existence values and assigning the endpoint flag true exactly for endpoints of a positive four-chain. Conversely the CNF forces every actually occurring chain flag, so each forbidden configuration contradicts a clause. Positive and negative signs on unselected triples are unrestricted.

Run `node verify.mjs centered`, `node verify.mjs fifteen`, `node extremal-examples.mjs` and `node count-extensions.mjs` in this directory. Optional start and exclusive end arguments restrict a census replay. The solver and independently implemented RUP checker are in the parent directory. These receipts concern finite combinatorics. The separately enrolled Lean candidate on the registered H2 target has its own checker.
