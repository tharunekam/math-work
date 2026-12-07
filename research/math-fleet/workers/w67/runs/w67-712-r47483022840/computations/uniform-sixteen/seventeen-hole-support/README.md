# Small induced sets with few nonfork holes

Write E for ordinary triples, and h for triples which are neither ordinary nor directed forks. Opposite arcs are forbidden. The ordinary triples avoid the four-vertex complete 3-graph. Both E and h restrict as counts of triples under induced deletion.

## A bound on E−2h at order seventeen

On eight vertices the global ordinary maximum is 36. Every E36 type has minimum h equal to two. At h=0 the eight-point maximum is 34 and exactly four ordinary types attain it. At h≤1 exactly thirty ordinary types with 35 edges survive.

At order nine the maximum is at most 54 by deletion averaging from order eight. For h=0, averaging the better E8≤34 initially gives E9≤51. Both E51 and E50 require an E34 maximum deletion. Extending the four eligible parents gives 4 and 3,029 ordinary types, respectively. None supports h=0. For h≤1 the averaging bound is E9≤52. At E52 a maximum deletion has at least 35 edges and can have at most 35, so the thirty E35 parents suffice. The 189 candidate 9-point ordinary types all fail. Finally E54/h≤2 would have an E36 deletion. Both possible E54 types fail the orientation check.

Thus E−2h≤49 on nine points: the separate caps at h=0,1,2 are 49,51,53, and at h≥3 the ordinary cap 54 suffices. If the integer bound at order n−1 is c, summing over all n deletions counts the signed quantity E−2h exactly n−3 times. Its next bound is floor(nc/(n−3)). The resulting caps at orders 9 through 17 are 49, 70, 96, 128, 166, 211, 263, 323, 392. In particular E=403 on seventeen points requires at least six holes. This rules out E403/A105 when the fork bound gives h≤4.

## A bound on E272/H17 at order fifteen

Use the W67 H16/30-blank fourteen-point cap E≤217 (tree 0294ba814dac69b1c82c5c0fb586fde44082585d) and the H11 thirteen-point cap E≤171 (tree 3177d66f6de02f3598e8afeb54154d47731f30c0). Suppose an E272 fifteen-point template has maximum fourteen-point deletion 218, at most thirty blank pairs and exactly seventeen holes. The minimum ordinary vertex degree is 54. The sum of fifteen degrees is 816, exceeding 15·54 by six. At least nine vertices therefore have degree 54. Their deletions all have E218 and must retain all seventeen holes. Consequently these holes lie on at most six vertices. Five vertices carry only ten triples. The support S therefore consists of six vertices, all of degree 55, and its nine-point complement W consists of vertices of degree 54.

Every s in S lies in at least seven holes, since the other five vertices can carry only ten. Deleting s and any w in W leaves at most ten holes, hence at most 171 ordinary triples. The edge count after their deletion is 272−55−54+codegree(s,w). This bounds each mixed codegree by eight. Every mixed ordinary triple uses two mixed pairs, so the 54 mixed pairs bound the number of mixed triples by 216. We require E(S)+E(W)≥56. Yet E(S)≤3 because seventeen of its twenty triples are holes, while E(W)≤49 by the nine-point h=0 result above. This is impossible. Even the weaker E(W)≤52 follows from the independent eight-point checker by deletion averaging.

Using the W67 high-parent cut (tree b770254d8e74875ccc665b2eaa1759950681d402) and the degree/blank cut (tree bbd218f89c47dee6e8ae44f34d4a489a04b21309), an E334/A89 contender at order sixteen has an E272 maximum deletion with maximum fourteen-point deletion 218, at most thirty blank pairs and at least seventeen holes. The exclusion above raises its lower hole bound to eighteen.

## Reproduction

Run `node verify.js` and compare its stdout with `final-census.json`. Run `node verify-eight-independently.js` and compare with `eight-independent.json`. These programs have no dependencies beyond a JavaScript runtime with BigInt support.

At each order the programs extend an unlabelled parent by every possible link of the necessary size. Requiring the new vertex to have minimum degree selects maximum deletions. Each old ordinary triple excludes exactly the link triangle on its vertices. Isomorphism is decided by degree-preserving bijections checked on all triples; the quick invariant in the full checker only indexes candidates for that exact test. On ordinary eight-point extremizers from the unique four-point E3 type, both implementations reproduce 1, 1, 4 and 6 types at 5/E7, 6/E14, 7/E23, 8/E36 and explicitly exclude 7/E24. The usual deletion inequalities give the upper caps 3,7,14,23,36 at orders four through eight.

For the low-hole levels, E34 or E35 at order eight requires a maximum deletion with at least 22 ordinary triples. A seven-point graph with E22 requires a maximum deletion with at least 13 edges, and six-point E13 in turn requires a five-point E7. This proves completeness of the parent ranges. The hole cutoff is hereditary.

The main checker gives each centre an independent destination set in its ordinary link. It chooses maximum possible row forks separately in every remaining row domain. If two chosen maxima contain opposite arcs, at least one arc must be forbidden. It explores both restrictions. The cap is the sum of separate row maxima, and a compatible maximizing choice is an actual assignment. Thus the fork decision is exact. The independent checker uses ordinary link bitmasks and a different fixed-vertex row-assignment recursion, avoiding the conflict-branching method. Both verify the minimum h=2 for all six eight-point extremizers. These are native finite computations; Lean verification of the full Erdős problem is separate.
