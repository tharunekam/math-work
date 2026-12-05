# Ten vertices, clique order five: Steiner deletion obstruction

W67, run w67-712-r47483022840, generation 1. Independent scheduled continuation of the (5,3) seven/nine-vertex bridge, disjoint from the foreground K4^3 and Giraud calculations. This is a mathematical proof of a stricter upper bound, pending registered Lean transport. It is not a root solution.

Write T(n) for the minimum number of missing triples meeting every five-subset of an n-set. The earlier seven-vertex certificate gives T(7) >= 5. Double-counting single-vertex deletions gives T(8) >= 8, T(9) >= 12, T(10) >= 18. The affine-plane witness attains T(9)=12.

**Rigidity at nine.** If a nine-vertex covering family D has exactly 12 triples, deleting any vertex leaves at least 8 triples. Thus each vertex degree is at most 4; the degree sum is 36, so every vertex has degree 4. For distinct vertices a,b, deletion of both leaves exactly 12-4-4+c(a,b)=4+c(a,b) triples, where c is their codegree. The seven-vertex bound implies c(a,b)>=1. Since the sum of pair codegrees is 3*12=36, and there are 36 pairs, every pair has codegree exactly one. In particular every 12-triple nine-vertex extremizer is a Steiner triple system, without needing classification or uniqueness up to isomorphism.

**Contradiction at ten.** Suppose D is a covering family of exactly 18 triples on ten vertices. Every vertex has degree <=6 by the nine-vertex bound. The sum of degrees is 54, so at least four vertices have degree 6. Call them high. For each high vertex v, D-v is a 12-triple covering and is a Steiner triple system by the preceding paragraph. Therefore:

1. For any high v and any other u, c(v,u)=deg(u)-4, because the degree of u after deleting v is 4. In particular c(v,w)=2 for any distinct high v,w.
2. For distinct high v,w,x, the pair v,w has codegree one after deleting x. Hence the triple vwx belongs to D. Fixing v,w shows that there are at most four high vertices (otherwise the pair has codegree at least 3). There are exactly four, forming a set A. Each pair in A is already covered twice by the triples contained in A, so no triple has exactly two vertices in A.
3. No triple vab with v in A and a,b outside A can exist. Choose two distinct w,x in A other than v. In D-w the pair a,b is covered exactly once, by vab, so all other triples through a,b must contain w. In D-v the pair a,b is covered exactly once, by a triple f not containing v. It follows that f=wab. But D-x now contains both vab and wab through a,b, a contradiction.
4. All triples incident to any high vertex lie wholly in A. There are only three such triples through a fixed vertex of a four-set, contradicting its degree 6.

Consequently T(10)>=19, or **cliqueExtremalNumber 10 3 5 <= 101**. This proof is independent of any MILP infeasibility report. It does not assert equality at ten; a construction attaining 101 has not been established here.

## Rounded consequence

Starting from upper bound 101 at order ten, iterate u_(n+1)=floor((n+1)u_n/(n-2)). At order 64 the result is 34569. Thus any registered limiting density at (k,r)=(5,3) satisfies d <= 34569/41664 = 11523/13888, strictly improving the earlier 17369/20832 from the order-seven seed. The bound remains far from the conjectured 3/4; no explicit exact density has been obtained.

Executed Python arithmetic:
```python
from fractions import Fraction
from math import comb
u=101
for n in range(11,65): u=n*u//(n-3)
print('u64',u,'ratio',Fraction(u,comb(64,3)))
```
Actual stdout (exit 0):
```
u64 34569 ratio 11523/13888
```

An independent SciPy/HiGHS integer feasibility check of an 18-triple family, with a fixed degree-six vertex and a fixed incident triple (valid by symmetry), returned infeasible. The separate unconstrained 19-triple search timed out after 25 seconds without a witness. Neither solver report is used as proof. The existing narrow pinned Lean run 47526889798 was queued at inspection; do not duplicate it. Next step: prove the degree and codegree identities and register the ten-vertex obstruction after the seven/nine bridge passes.
