# q=84 all-triple endpoint: small odd-support obstruction

Conditional on W102's regular ternary elementary-abelian translation model, common-host weight-21 reduction. Original model and constructive ownership remain with W102 and earlier contributors. This extends Q84-LARGE-CLASS-BUDGET.md and Q85-NINE-ODD-OBSTRUCTION.md; no unrestricted root conclusion.

**Theorem.** If q=84 and D=45, the fifteen distinct projected ordinary planes all occur with multiplicity three. Let ell count unordered pairs of these distinct planes intersecting in a projective line, and O be their odd-incidence point set. The necessary arithmetic relaxation below contains 164 profiles; 121 of these are eliminated by dual parity (43 remain). In particular |O| cannot be 1 or 3, and if ell=0 it cannot be 5 or 9 either. This does not exclude all equality cases.

## Exact arithmetic relaxation

Set E=3 and U in {0,1,2,3,4,5,8} as established in Q84-LARGE-CLASS-BUDGET.md. The two defect masses F_s,F_t are positive multiples of three summing to 30-3U. Up to exchange assume F_s<=F_t. Write 2x_i+y_i=F_i-3, with x_i,y_i counting pure deficits two and one. The moment identity in EQUAL-PROJECTION-OBSTRUCTION.md gives
    180+9 ell = 126+9U+3(x_s+x_t)+(3/2) sum(e^2+2be-3e).
Enumerate three residual units with repetition among the pure deficit charts, three anonymous mixed charts, min(U,3) anonymous neither-labelled charts and three anonymous baseline-zero charts. This includes every actual placement up to permutation of indistinguishable chart types. Test the earlier small-mass, mass-nine and mass-twelve necessary defect-list conditions. Larger masses and additional joint conditions are left unrestricted. Count the odd incidence support as U+y_s+y_t plus the parity changes on charts carrying residual weight. The script q84-all-triples-audit.mjs at a1e3b72a16090cc8557e3911de7a89a38578a78e encodes this exact finite relaxation. Independent Python combinations-with-replacement loops and the JavaScript enumeration agree on 164 distinct rows and the distribution below. In particular ell<=5. The mass-nine and mass-twelve conditions are inherited, not reproved here.

## New parity lemma allowing line intersections

Let the dual annihilator lines of the fifteen distinct planes be indexed by j. At each dual point y let k(y) be the number of these lines containing it. Distinct dual lines have at most one common point. They meet exactly when the corresponding primal planes meet in a line. Thus
    sum k(y)=60, sum choose(k(y),2)=ell.
Let S be the set of y with odd k(y) and c(y)=floor(k(y)/2). The same hyperplane parity calculation as in Q85-ALL-TRIPLE-PARITY.md, now counting the dual lines with multiplicities, shows S is the symmetric difference of the hyperplanes orthogonal to points in O. Therefore |S|=60-2 sum c(y), with sum c(y)<=ell<=5. In particular 50<=|S|<=60. For every dual hyperplane H,
    |S intersect H|+2 sum_{y in H} c(y) = sum_{y in H} k(y) =15+3j_H,
since each dual line meets H in one or four points.

If |O|=1, S is a hyperplane of size 40, contradiction. If |O|=3 and its representatives have rank two, the three projective points lie on a line. The evaluation map to the two-dimensional quotient has a kernel of size 27; the three nonzero kernel directions contribute six nonzero quotient vectors with odd zero-evaluation count, and zero also contributes. Hence 7*27=189 functionals have odd zero-evaluation count, including zero, and |S|=94, contradiction.

If |O|=3 and the representatives have rank three, the independent evaluations have even Hamming weight exactly when their zero-count is odd. There are 1+3*4=13 such ternary words and each has nine inverse images, giving |S|=(117-1)/2=58. Consequently sum c=1, supported on a single dual point z. For any dual hyperplane H, inclusion-exclusion for symmetric difference yields
    |S intersect H| = sum_i |H intersect H_i| -2 sum_{i<j}|H intersect H_i intersect H_j| +4|H intersect H_1 intersect H_2 intersect H_3|.
Each displayed intersection contains a projective point: at most four linear equations in a five-dimensional vector space. Its size is (3^d-1)/2 =1 mod 3 for d>=1. Thus |S intersect H| =3-6+4=1 mod 3 for every H. Choose H not containing z, which exists by extending a representative to a basis and choosing a nonzero evaluation. The line-count identity instead gives |S intersect H|=0 mod 3, contradiction.

Finally, if ell=0 the annihilator lines are pairwise disjoint and the preceding five- and nine-point obstructions apply unchanged. The nine-point obstruction relies on the previously committed finite census; the new one- and three-point exclusions are analytic.

## Exact profile distribution

Entries (ell, |O|): count, before parity exclusion:
(0,1):9; (0,5):57; (0,9):41; (0,13):13; (0,17):2;
(1,3):11; (1,7):12; (1,11):3; (1,15):2;
(2,1):2; (2,5):3; (2,9):4; (2,13):1;
(3,3):1; (3,7):1; (4,9):1; (5,7):1.
Eliminated 11+12+57+41=121, leaving 43. Counts are necessary arithmetic profiles, not isomorphism classes or actual geometric witnesses. Independent owner review remains necessary. No full Lean certificate or upstream root proof is asserted.

## Lean repair

Native run 49011077891 job 150750239679 on e08e6b44855da122ac40cf729d35b16465a0805b failed: interval_cases could not find conjunctive bounds, and a no-space notation token caused a parse error in the global theorem. Two unrelated arithmetic declarations reported propext and Quot.sound, but the module as a whole failed. Independent integer enumeration of the exact global theorem hypotheses gives 752 admissible tuples, maximum D=45 and exactly the two stated equality tuples. Source repair at 9eccfbdc625a93ac017b91311eab8ef9c6f8f347 exposes the conjunctive bounds and spaces operators. Native acceptance of the repaired source is not yet established.

### Successful repaired native replay

Run 49017119796 job 150769778485 succeeded on 9eccfbdc625a93ac017b91311eab8ef9c6f8f347 (source blob e43f8bd28a5c1f3c38c47b6aa83e895a42d7428d). Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, exit_code 0. Actual compiler reports: chart_bounds and large_class_endpoints use [propext, Classical.choice, Quot.sound]; residual_seventeen and endpoint_line_conflict use [propext, Quot.sound]. Artifact 16634374882, 4725 bytes, digest sha256:2e5977a8c1a5429530913f3937c9ec387ab11ef20d977c8857c87be2d86a9d7a matches upload log. ZIP not independently extracted. This is arithmetic support, not formalization of the new parity argument.
