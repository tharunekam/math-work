# E218 with seventeen holes and at most thirty blank pairs

This packet excludes a fourteen-vertex oriented tetrahedron-free template with 218 ordinary triples, seventeen exceptional nonfork triples and at most thirty blank pairs. The preceding H≤16 exclusion gives the same conclusion for every hole count through seventeen. The finite verification consists of complete native searches and exact integer linear-combination certificates. Formal verification of the complete finite census in Lean remains pending.

## Earlier finite inputs

The E173/E174 extension packet and the saturated E172/H≤16 extension packet imply that an E218/H17 template in this blank range has maximum thirteen-point ordinary deletion exactly 172. Every deletion of a vertex incident with a hole has at most 171 ordinary triples. The fourteen deletion counts sum to 2398, so at least four vertices avoid all holes.

The H20 packet supplies the complete inherited order-twelve roster and the marked F161 deletion argument. That argument reduces 338 potential hole-degree profiles to 32. The exact previous files, immutable tree identifiers and applicability are recorded in result.json. The script predecessor.cjs reproduces these profiles from the earlier signed bounds. Its output is compared with tight124.json during verification.

## Marked order-twelve searches

Every twelve-point restriction has at least 36 arcs. The complete input contains 257,959 E133 types, 4,881 E134 types, 89 E135 types and four E136 types. The E133 roster is complete under the inherited H≤21 and31-blank conditions. Each restriction used here satisfies those conditions.

The seven searches in first-pass.json establish the following bounds.

| Required vertices avoiding every hole | Ordinary count | Excluded hole budgets |
| --- | --- | --- |
| Three | 133 | At most 13 |
| Three | 134,135,136 | At most 17 |
| Two | 134 | At most 13 |
| Two | 135 | At most 16 |
| Two | 136 | At most 17 |

The two-deletion recurrence with these bounds leaves twelve profiles. Every profile has exactly four hole-isolated vertices of ordinary degree 46 and ten other vertices of ordinary degree 47. Eight profiles have exact integer separating certificates in marked-pair-cert-0-of-1.jsonl. In the four remaining profiles every supported vertex lies in between four and six holes.

## Forced ordinary counts

Write I for the four hole-isolated vertices and S for the other ten vertices. Deleting one point from each part leaves three hole-isolated vertices and at most thirteen holes. The marked bound gives at most 132 ordinary triples, so every mixed ordinary codegree is at most seven.

Let e_j count ordinary triples with exactly j vertices in I. Summing the forty mixed codegrees gives 2(e_1+e_2)≤280. Thus e_0+e_3≥78. The ordinary maxima on ten and four vertices give e_0≤75 and e_3≤3. All these inequalities are equalities. Consequently E(S)=75, E(I)=3 and every mixed ordinary codegree is seven. The total ordinary degree on I gives e_1=105 and e_2=35.

For v in S, let L_v be its ordinary link on I, and write l_v for its size. The mixed codegree equations give d_S(v)=19+l_v. A five-edge graph on four vertices contains at least two triangles. Since three of the four triples of I are ordinary, a link with five edges would create an ordinary tetrahedron. Hence l_v≤4 and d_S(v)≤23.

The complete twenty-type E75 catalogue has ten types with all degrees at most 23. Their degree multiplicities are 21 repeated t times, 22 repeated5−2t times and 23 repeated5+t times, for t equal to0,1 or2. Every link in every E75 type has independence number at most four. The proof-only verifier checks this by testing all five-element destination sets.

For i in I, write g_i for its ordinary degree within I. There is one point z with g_z=3, and the other three have g_i=2. If a_i counts ordinary triples with i and two points of S, while b_i counts ordinary triples with i, another point of I and a point of S, then a_i+b_i+g_i=46 and2a_i+b_i=70. Therefore a_i=24+g_i and b_i=22−2g_i. In particular S together with z has 102 ordinary triples. Its ten-point deletions have at most 75 triples, which forces deg(L_v,z)≤l_v−1 for each v in S.

## Complete attachment constraints

Exhausting all 729 directed or blank assignments on I gives fifteen isomorphism types with precisely one fork. For each type, exhaust all 81 ways to attach one point of S. The ordinary tetrahedron condition,2≤l_v≤4 and the preceding inequality at z leave 338 total attachment types.

Each count variable specifies an attachment type and its outgoing degree a within S, with0≤a≤4. The multiplicities of link sizes 2,3,4 are t,5−2t,5+t. The sum of the quantities a(a−1)/2 is 28 because S has 75 ordinary triples and seventeen holes. The total number of arcs is at least 61.

For every pair of attachment types, the model introduces the possible blank or directed pair states. A directed pair also records its source's outgoing degree a. If I_p and O_p are the incoming and outgoing masks of an attachment, the four possible ordinary triples using that pair and one point of I have mask

\[
\{0,1,2,3\}\setminus\bigl((I_p\cap I_q)\cup O_{\mathrm{source}}\bigr).
\]

For a blank pair the source contribution is empty. A pair state is discarded if an ordinary pair shared by L_p and L_q has both endpoints in this mask. That condition is precisely the remaining tetrahedron obstruction on the six vertices. The independent verifier checks all 14,061 such local combinations directly from their directed rows.

The pair variables obey the following necessary integer count identities and inequalities.

- Every point of S belongs to nine pairs in S. A point with attachment type p has exactly7−deg(L_p,i) ordinary mixed triples through each i in I.
- A point with outgoing degree a in S sources exactly a directed pairs. At a destination, an incoming pair from a source of degree a contributes a−1 forks. Adding the destination's own a(a−1)/2 forks gives a value between 11−l and 13−l, since its hole degree lies between four and six.
- Every pair of link-size classes has its prescribed total number of pairs. The number of pairs entirely within one attachment type is bounded by its type population and the full link-size population.
- For i in I, let T_i count its outgoing arcs to S. The number of forks using i and two points of S is 19 when g_i=2 and 18 when g_i=3. It equals T_i(T_i−1)/2 plus the sum of outgoing degrees within S of points that point to i. A convex distribution over T_i=0 through10 supplies a necessary linear condition.

Every genuine template supplies nonnegative integer values for these variables. Each variable has a finite count bound, at most ten for a vertex count, one for a T_i choice and45 for a pair count. All45 cases, comprising fifteen I types and three degree patterns, have separating vectors in pair-certificates.json. Verification uses integer arithmetic to show that a positive combination of necessary inequalities has an upper bound strictly below the minimum allowed by the variable bounds. Every case is excluded.

## Reproduction

Run `python3 verify.py` to reproduce the predecessor profiles, check the marked-cap recurrence, replay all eight profile certificates, reconstruct the complete local attachment domains and replay all 45 terminal certificates. The default check replays each certificate using integer arithmetic. Run `python3 verify.py --replay` to additionally compile and repeat all seven complete marked native searches. The native programs require a C/C++ compiler. The earlier profile model imports NumPy and SciPy to reconstruct its matrices.

Run `python3 generate_certificates.py` to search again for terminal separating vectors with SciPy. The resulting vectors may differ while proving the same finite inequalities. The frozen integer vectors and verifier determine the archived result.
