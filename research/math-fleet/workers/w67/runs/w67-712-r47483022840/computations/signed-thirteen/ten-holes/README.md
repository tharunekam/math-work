# Ten holes at signed count 161

Let E be the number of ordinary triples, H the number of nonfork holes, and F=E−H. The hypothetical thirteen-point case E171/H10 has signed degrees 37+sᵢ with nonnegative slacks summing to two. All results here concern this finite template.

## Largest ordinary deletion

Averaging and the signed-degree lower bound give 132≤M≤134. At M=134, delete an uncovered regular vertex, leaving E134/H10. At M=133, the E133/H9 exclusion leaves an uncovered vertex of slack one, and the parent is E133/H10. The source and both directed catalogues are included in this directory. Run `node verify-high.js` for both the ordinary-incidence enumeration and the independent signed-vector lookup.

| Parent | Ordinary types | Directions | Attachments with correct ordinary size | Signed-degree matches |
| --- | ---: | ---: | ---: | ---: |
| E134/H10 | 48 | 96 | 1,216,512 | 0 |
| E133/H10 | 1,694 | 13,915 | 305,448,165 | 0 |

At M=134 a separate test also finds zero tetrahedron-free attachments before testing signed degrees. At M=133 the independent method performs 56,995,840 vector lookups. The conclusion from these inputs is M=132. The 46 surviving degree multisets in `degree-profiles.json` contain at least five regular vertices of hole degree two.

## The remaining marked case

Deleting any such degree-two vertex gives E132/H8. Restoring it requires 39 ordinary triples and two holes on its 66 link pairs, hence exactly 25 forks. `node verify-low.js low-samples.json` checks the two-hole method against 548 four-vertex control cases and then tests the included three physical samples. Supply an array of parent records with outgoing masks R and hole masks H to process a larger shard. On the 400 oriented controls, the direct brute-force and degree-based implementations agree on all 37,718 accepted and 7,351 tetrahedron-rejected marked placements after degree checks.

The full enumeration of irregular E132/H8 parents depends on completeness of the eleven-point input lists. The outstanding E100/H6 check is recorded in `../../../verification/E100-H6-provenance.md`. A signed-regular parent needs a separate analysis. No complete ten-hole exclusion is claimed here.

## Twice-deleted degree condition

Call a regular vertex certified if deleting it leaves all twelve signed degrees equal to 31. For two certified vertices a,b, their signed codegree is six. Each old vertex j has signed degree 25−sⱼ+wₐᵦⱼ in the eleven-point deletion, where w is 1 for an ordinary triple, −1 for a hole, and 0 for a fork. It follows that all eleven signed degrees are at most 26. A shared hole on two certified degree-two vertices leaves E100/H7 or E101/H8 after deleting just those vertices. A certified degree-two/degree-three pair on a shared hole leaves E99/H6 or E100/H7. Removing the third point of a shared hole leaves F10=69+sⱼ. High signed ten-point examples exist, so this equality requires examining the marked parent. These identities and their counting hypotheses are formalized in `FleetHelpers/TenHoleDeck.lean`.
