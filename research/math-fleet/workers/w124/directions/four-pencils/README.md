# Four disjoint external planes, 66 local pencils, and an explicit incompatible prefix

The 69 shared six-blocks on 66 directions contain all 26 projected triples on each of the disjoint 13-sets X and Y, with no repeated direction pair. Lifting the rows gives 69 rooted Steiner planes and four disjoint external planes on 133 points. The four materialized ambient incidence tables and exhaustive independent checker are included.

At each direction p there is an explicit pencil of 13 six-blocks. It includes all shared rows through p; its other rows partition the remaining neighbors of p into sets of five. Every such row respects the two projection populations and avoids all direction pairs already used in the shared packing. The 66 separately witnessed pencils supply 444 additional row occurrences. The pointwise pencil verification covers all 4,290 ordered pairs. Across pencils, 1,035 center pairs already agree on a shared row and 32 further center pairs choose the same residual row.

## Counting joint secants and tangents

For a six-block B let its type be (|B∩X|, |B∩Y|). A complete S(2,6,66) with either 13-direction projection meeting lines in 0, 1, or 3 points has 26 secants, 91 tangents, and 26 disjoint blocks relative to that projection. A secant of both projections would partition a rooted plane's six root fibres as three plus three. The two six-point halves have 36 crossing pairs. Each crossing triple contributes two, and every root triple stays in one half. Therefore exactly 18 of the 20 nonroot triples cross the halves, leaving two pure triples. Two opposite sections on X use both, leaving none on Y. Thus a common secant cannot occur with the stated four external sections.

Let a and b count the blocks of types (3,1) and (1,3). Counting all 169 crossing X–Y pairs and using the marginal populations gives n11=169−3(a+b), n01=−78+2a+3b, n10=−78+3a+2b, n00=78−2(a+b). Our 52 secants fix a=13 and b=26, so no subsequent block can avoid both sets. At any direction p, let r be its number of missing blocks. Let x and y be the required numbers of future rows through p touching X and Y. For p outside X, x is its remaining uncovered pairs with points of X. For p inside X, x=r. The analogous formula gives y. The remaining populations of (1,0), (0,1), and (1,1) at p are r−y, r−x, and x+y−r.

## Explicit joint refutation

The 69-block prefix has no complete extension retaining the two projections. Its 31,526 admissible residual rows yield a 10-node exact-cover refutation with 3 empty leaves. The independent tree checker reads the prescribed pair at each node, enumerates every possible four-point addition from common available neighbors, imposes the necessary local populations above, and checks exact equality with the supplied child rows. This proves the absence of a joint extension for this input. The question of a full space is open.

```sh
python3 -B verify-pencils.py deep69.txt deep69-pencils.txt > checked-pencils.json
cmp checked-pencils.json deep69-receipt.json
python3 -B refute-check.py deep69.txt deep69.refutation.json > checked-refutation.json
cmp checked-refutation.json deep69-refutation-receipt.json
python3 -B build.py deep69.txt rooted-templates.json rebuilt --materialized
python3 -B verify.py rebuilt > rebuilt/receipt.json
diff -r model69 rebuilt
```
