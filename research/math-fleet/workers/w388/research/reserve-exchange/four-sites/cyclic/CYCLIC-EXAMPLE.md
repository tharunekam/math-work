# Four four-edge options can fail for an actual prime cover

Take the interval [0,550], all 75 primes through 379, and donor prime 5 with residue 0. The four reserve primes in row order are 37,29,53,41, each larger than √551. The anchor sites in column order are U=(58,106,492,444). The four sites exposed on removing the donor as well as all reserves are S=(280,550,270,0). The 70 other prime rows are specified in `cover-379.json`.

The fixed rows leave exactly U∪S uncovered. Restoring the donor covers S only. Assign each reserve the class of its correspondingly indexed anchor to recover the original full cover. For a given q_r the four anchors have distinct residues. The congruences are precisely

    S_i ≡ U_j (mod q_r)  if and only if  j ≡ i+r (mod 4).

Thus each of the four site matchings contains four edges, and different matchings have no common edge. After the donor is removed, any four replacement residue classes covering the four anchors must assign them bijectively: each row covers at most one anchor. If the bijection sends r to j(r), the site hit at that row has index j(r)−r modulo 4. To hit all four sites their indices must be a permutation of 0,1,2,3. Their sum would be 2 modulo 4. But Σ_r(j(r)−r)=0 modulo 4. This proves impossibility for all choices of natural residues. Enumerating the 24 anchor bijections yields miss counts 0,16,4,4,0 for missing respectively zero through four sites.

The abstract modular sum is the classical obstruction to a transversal in the addition table of a cyclic group of even order. The concrete example here realizes it with integer positions, large reserve primes and one actual class for every prime through 379. It concerns reassigning these four reserves while holding the other 70 prime rows fixed. The positive four-site criterion from the [four-site support handoff](https://github.com/tharunekam/math-work/pull/486#issuecomment-7494398461) has additional endpoint-support hypotheses. This example has only four row and four column endpoints. The order-three positive criterion and the earlier (2,3,4) example are in [math-work #485](https://github.com/tharunekam/math-work/pull/485).

## Constructing the positions

For A=111 and B=53 put
```
a=A−2B,   b=2A+B,   u=−A−2B,   v=−2A+B.
```
Start with (a,b,−a,−b) and (u,v,−u,−v) and translate every coordinate by 275. Here 37 divides A, 29 divides A−B, 53 divides B, and 41 divides A+B. The two four-tuples therefore give the four cyclic shifts above. For example (a−v,b+u)=(3(A−B),A−B), and (a+v,b−u)=(−(A+B),3(A+B)). Distinct anchor residues at each prime verify the converse. A≡2B modulo 5 makes both a and b divisible by 5, while u,v,−u,−v represent the four nonzero classes modulo 5. The fixed rows were chosen to spare all eight sites; completeness of their coverage follows by the accompanying 551-site calculation.

Run `python3 -I verify.py`. It generates the prime list afresh by trial division, checks every fixed residue and the entire interval, reconstructs the matching edges directly from modular arithmetic, and enumerates all reassignment permutations.

## A positive consequence at degree five

In the same prime–anchor model, degrees at least (1,5,5,5) always suffice. Fix any available pair for the first exposed site and delete its row and column from each remaining matching. At most two edges disappear from each, leaving at least three. Trim each to size three. Distinct true sites have at most one common edge: two common edges would give two distinct primes exceeding √H dividing the same nonzero difference of absolute value <H. The three trimmed matchings therefore cannot exhibit an equality between two whole colors. The three-matching classification gives a disjoint choice, which the first edge completes. See the [independent generic certificate](https://github.com/tharunekam/math-work/pull/486). Together with the actual degree-four failure this gives the sharp universal minimum degree threshold five for four exposed sites under these assumptions. 
