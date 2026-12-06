# Two exclusions at sixteen colours

Consider a tetrahedron-free template on sixteen colours. Write E for its ordinary triples and A for its directed pairs. A fork is a triple containing two arcs with the same source. Every fork is a missing ordinary triple, and a triple has at most one fork source. Let h count the other missing ordinary triples, called holes. Restrictions preserve hole status on the retained triples.

We use the established hereditary upper bound of 171 ordinary triples at thirteen colours for h≤11. Single-deletion averaging, (n−3)E≤nM when every single deletion has at most M edges, gives 217 at fourteen and 271 at fifteen. The finite hereditary proof and its independent replay are in the W67 eleven-hole thirteen-colour packet.

## 333 ordinary triples and 92 directed pairs

Let dᵢ=6+uᵢ be the outdegree and bᵢ the blank degree. There are 28 blank pairs. Counting forks gives Σu=−4 and Σu²=18−2h. Since u²≥|u|, h≤7. Thus every deletion has E≤271. Write Dᵢ=62+gᵢ for ordinary degree. Then gᵢ≥0 and Σg=3·333−16·62=7.

Write hᵢ for incident holes and Qᵢ=uᵢ(uᵢ+1)/2. The missing triples incident to i consist of its own forks, the forks at each source j→i using i as a target, and its incident holes. Subtracting these from 105 gives Dᵢ=45+5bᵢ−Qᵢ−Σ(j→i)uⱼ−hᵢ. Consequently

    Σ(j→i)uⱼ = 5bᵢ−17−hᵢ−Qᵢ−gᵢ.

As Qᵢ≥0 and Qᵢ≥uᵢ, the identity and ΣQ=7−h give 5bᵢ≤24+gᵢ−(h−hᵢ). In particular bᵢ≤6. If C meets all holes, its complement has a fork on each four-set. Its blank graph is a forest or has just one cycle, which is a triangle; see the W67 `uniform-fourteen/blank-cycle-cover/THEOREM.md` characterization. In particular Σᵢ∈C(bᵢ−1)≥28−16=12. A cover of size at most two is impossible, so every vertex misses at least two holes. The improved degree bound is bᵢ≤5. A cover of size three must consist of three degree-five vertices, each consuming gᵢ≥1+(h−hᵢ)≥3, contrary to Σg=7. Therefore h≥4 and every covering set has at least four vertices. For h≥4, Cauchy–Schwarz gives Σ|u|≤√160<13, so the negative mass is at most (12+4)/2=8. The incoming identity now gives 5bᵢ≥17−8=9. Thus all blank degrees lie between two and five.

For fixed h, generate each h-hole system on sixteen vertices up to isomorphism. Extend by three point-incidence types, reject repeated triples, and canonically rename the hole labels and sort point types. The generator first refines hole colours by the multiset of intersection sizes with all other colour classes. It tries every ordering inside the remaining classes. This refinement is invariant under every hole renaming, and equality of the canonical incidence masks exhibits an isomorphism.

For a potential blank triangle T that is not a hole, an outsider v sends at least two arcs to T unless a hole uses v and two vertices of T. The four-set T together with v contains no other possible fork centre. Let m be the number of distinct outsiders with such a hole. Relax by allowing any m outsiders to send zero to three arcs; the others send two or three. Writing r(v) for the incoming arc counts gives the two constraints

    Σ(v∉T)r(v) = 27−Σ(i∈T)(bᵢ+uᵢ),
    Σ(v∉T)uᵥr(v) = Σ(i∈T)(5bᵢ−17−hᵢ−Qᵢ−gᵢ).

Allow every signed degree histogram with the required sum and sum of squares, all bᵢ from two to five, and all gᵢ from zero to seven. For a single point the number of incoming neighbours is 9−bᵢ−uᵢ. Its signed incoming weight must be achievable from that many other vertices. The native implementation uses extrema for this test and the joint triangle sums. Its lower joint extremum assigns exemptions to the largest deviations and fills the lowest deviations first to the requested arc count; reversing both orders gives the upper extremum. The separate Python implementation enumerates exact subset weights and records all integer combinations of outsider arc counts and weights by dynamic programming.

For each shape let F include its holes and all possible nonhole blank triangles in this relaxation. Any vertex set avoiding F induces a blank forest by the characterization. A graph with t designated triples on n≥1 vertices, inducing a forest on every set avoiding the triples, has at most n−1+t edges. For t=0 this is the forest bound. For t>0 apply induction after each vertex deletion. If tᵢ triples contain i, the deletion has at most n−2+t−tᵢ edges. Summing gives (n−2)e≤n(n−2)+(n−3)t, so e<n+t since n≥3. Integrality proves the assertion.

Accordingly the 28 blank edges require |F|≥13. A deletion at i still contains 28−bᵢ≥23 blank edges, so at least nine members of F must avoid every i. The two implementations give identical counts.

| h | Hole systems | Minimum cover size at least four | At least 13 possible triples | Every singleton leaves at least nine |
|---:|---:|---:|---:|---:|
| 4 | 66 | 1 | 0 | 0 |
| 5 | 445 | 8 | 0 | 0 |
| 6 | 4,277 | 149 | 0 | 0 |
| 7 | 53,286 | 4,148 | 10 | 0 |

This eliminates E=333, A=92 without using an ordinary seventeen-vertex bound.

## 332 ordinary triples and 93 directed pairs

Here there are 27 blanks, Σu=−3 and Σu²=9−2h, hence h≤3. Write Dᵢ=61+gᵢ. The fifteen-colour deletion bound gives gᵢ≥0 and Σg=3·332−16·61=20. The incident-degree identity now yields 5bᵢ≤19+gᵢ−(h−hᵢ). Every cover has Σ(bᵢ−1)≥27−16=11. If a pair covers, its two blank degrees sum to at least thirteen, forcing its two g-values to sum to at least 65−38=27, impossible. This also excludes smaller covers by extension. Thus h=3 with three disjoint holes. Choosing a point of minimum blank degree in each makes a cover with degree sum at least fourteen, so the nine supported points contribute at least 42. Here Σu²=3 and Σu=−3, so precisely three deviations are −1 and all others are zero. The degree identity implies 5bᵢ≥16−3=13, hence bᵢ≥3 everywhere. The seven outside points contribute at least 21 more, exceeding the total blank degree 54.

## Reproduction

Run `python run.py` in this directory with Python 3.10+ and a C++20 compiler. It generates the shape rosters from the empty system and runs both complete checks. The accompanying receipt records hashes and counts. These are exact finite obstructions outside Lean.
