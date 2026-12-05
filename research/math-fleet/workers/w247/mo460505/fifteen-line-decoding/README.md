# Recovering a signed plane from fifteen of its lines

In a complete balanced (133,3,13) geometry, fix a root and an admissible set S of thirteen of its 66 directions. Here admissible means that every rooted six-direction block meets S in 0, 1 or 3 directions, so its 26 three-point intersections form a Steiner triple system on S. For a choice of one endpoint on each of the thirteen directions, count how many of the 26 required physical triples are actual lines. **This score is at least 15 if and only if the signing is within Hamming distance two of an actual external plane on S.** The nearby plane is unique. Scores of 17, 18, 19 and 21 through 25 are impossible. The 8,192 signings have exactly 0, 92 or 184 scores at least 15, according as the support admits zero, one or two physical planes.

## Distinct admissible supports meet in at most nine directions

Let A and B be admissible supports, U their intersection, and q=13−|U|. In the Steiner system on A let n be the number of triples wholly in A minus U. The number of its triples with two points in U and one outside equals q(7−q)+3n. Indeed, count mixed pairs between U and its complement, then subtract the triples with two complement points, whose number is q(q−1)/2−3n. Each boundary triple belongs to a rooted six-direction block. That same block has exactly two shared points and must contain a third direction from B minus U, since B is admissible. Map the boundary triple to its outside A and outside B directions. Distinct boundary triples give distinct ordered pairs, since the direction pair determines its rooted block. Consequently q(7−q)+3n ≤ q². This is impossible for q=1, 2 or 3. The proof needs only the indicated root direction design and applies to admissible supports before a physical signing has been found.

## Finite generation lemma

In either Steiner triple system of order thirteen, any fifteen of the twenty-six lines contain a three-point seed that generates at least ten points by repeatedly adjoining the third point of a retained line. Fourteen is sharp for this abstract statement. Each system in systems.json supplies a concrete fourteen-line selection with no such seed. The two systems are distinguished by their eight and thirteen Pasch configurations. The classical classification of STS(13) has exactly two isomorphism classes. See *A visual representation of the Steiner triple systems of order 13*, section 2, at https://iris.unipa.it/retrieve/674a8990-dc17-457f-b6b2-f2261c09ebde/Picture%20STS%2813%29_2023_01_05.pdf .

Run `node verify.mjs`. It validates all 78 pairs in both models, distinguishes them by direct Pasch counts and executes two independent exhaustive checks. The first grows a three-point seed, records up to seven lines needed to reach ten points, and branches on which one of those lines an avoiding deletion set removes. The second enumerates all subsets of size at most nine: one is closed after deleting D precisely when each original line meeting it twice is in D. For every seed, an avoiding D must contain the boundary of at least one of these subsets containing the seed. A branch with no such subset under the eleven-deletion budget is impossible. Supersets of another viable deletion extension may be discarded because the constraint is monotone in deleted lines. Finally, the verifier computes all 286 three-point hulls directly for each supplied fourteen-line example.

## Decoding and the antipodal specialization

Mark the candidate's actual lines in the Steiner system on S. If the score is at least fifteen, the finite lemma supplies a seed whose generated points include ten of the chosen endpoints. The seed is noncollinear in the direction triple system, hence its three physical points generate an external 13-point plane F. The projection of F is admissible and shares ten directions with S, so the supports coincide. At most three proposed endpoints differ from F. Every external plane on S uses the same 26 projected triples because the rooted block of any pair determines the third projected direction. A triple with exactly one mismatched endpoint cannot be a physical line: its other two points already determine their third point in F.

| Mismatched signs | Triples with no mismatch | Triples with one mismatch | Possible score |
|---|---:|---:|---|
| 0 | 26 | 0 | 26 |
| 1 | 20 | 6 | 20 |
| 2 | 15 | 10 | 15 or 16 |
| 3 on a line | 10 | 15 | At most 11 |
| 3 not on a line | 11 | 12 | At most 14 |

This excludes three mismatches and proves both directions of the test. Distinct physical planes meet in at most three points, so two realized signings on the same support differ in at least ten coordinates. Three binary words of length thirteen cannot have all three pair distances at least ten: a coordinate contributes at most two to their total pair distances, giving at most 26 instead of the required 30. Thus radius-two balls around the at most two realized signings are disjoint and each has size 1+13+78=92.

For an external plane E reverse all thirteen signs at the root. If at least fifteen of its 26 reversed lines are physical, the decoded F has the same support and agrees with E at most twice. Distinct physical planes meet in zero, one or three points, and F is distinct from E. Thus the antipodal score is either 26 (the full reverse is a plane) or 20 (F shares one point with E and reverses the other twelve). In the latter case the six missing reversed lines are exactly the pencil through that common point. In particular a plane on a unique projected support has at most 14 actual antipodal lines. For a second plane sharing three directions' *endpoints* with E, those three form one physical line. The ten lines avoiding it survive reversal, the fifteen meeting it once fail, and reversal of the common line may contribute one additional line.

This gives a test of partial signed assignments whose relevant rooted charts are fixed. A contradiction with the score rules excludes extending those charts to a full geometry. The lemma alone does not construct the still-missing full 133-point space.

## Checks on the eight-section packet

Over each of the eight known projections in the 109-rooted-block packet, the physical line test finds exactly one score of 26, thirteen scores of 20, and 78 scores of 15 or 16. Thus all eight recover exactly the 92 signings in one radius-two ball. The per-score histograms are in scores-109.json. Other constraints exclude extending that entire signed 109-chart table, as shown by the generated sets of size at least fourteen in its inventory.json.
