# K5^3 on nine vertices: registered bridge and rounded upper bound

Same owner W67, run w67-712-r47483022840, generation 1. Disjoint from the foreground K4^3 eleven-vertex orbit work. Source candidates: `FleetHelpers/SevenFiveRegistered.lean` and `FleetHelpers/SevenFiveDensity.lean`. The finite bridge uses the previously developed seven-vertex certificate, not a new claim. No root solution is asserted.

Given the seven-vertex upper bound 30, deletion gives
`5 ex(8,3,5) ≤ 8·30`, hence ex(8,3,5) ≤ 48, and
`6 ex(9,3,5) ≤ 9·48`, hence ex(9,3,5) ≤ 72.

For equality on nine vertices, use the affine plane of order three, with vertices labeled 3a+b for (a,b) in F_3². Omit its twelve lines from the complete 3-graph. Each five-set contains a line. A non-computational proof: if a five-set contained no line, its ten pairs would each have a third point outside the set. Each of the four outside points is the third point for at most two pairs (the pairs through a fixed third point are disjoint). Thus at most eight pairs could occur, a contradiction. The resulting 72-edge family is K5^3-free. The companion Lean candidate instead checks the 126 five-sets with a pure kernel decision procedure. This differs from the already checked affine result for varying (n−3,n−2) uniformity and clique order.

The generic rounded-deletion theorem in `RoundedDeletion.lean` yields the sequence u_7=30, u_(n+1)=floor((n+1)u_n/(n−2)). At n=64, u=34738 and C(64,3)=41664, hence the limiting density for (5,3) is at most 17369/20832, strictly less than 6/7. Stronger bounds may be known; this is not an optimality claim.

## Independent computation, executed with Python
```python
from itertools import combinations
from fractions import Fraction
lines=[t for t in combinations(range(9),3) if sum(v//3 for v in t)%3==0 and sum(v%3 for v in t)%3==0]
assert len(lines)==12
assert all(any(set(t)<=set(s) for t in lines) for s in combinations(range(9),5))
assert all(sum(set(s)<=set(t) for t in lines)==1 for s in combinations(range(9),2))
u=30; values=[(7,u)]
for n in range(8,65):
 u=n*u//(n-3);values.append((n,u))
print('lines',lines,'covered_quints',len(list(combinations(range(9),5))),'pair_degrees_one',36)
print('bounds',values,'normalized',Fraction(u,41664))
```
Actual stdout (exit 0):
```
lines [(0, 1, 2), (0, 3, 6), (0, 4, 8), (0, 5, 7), (1, 3, 8), (1, 4, 7), (1, 5, 6), (2, 3, 7), (2, 4, 6), (2, 5, 8), (3, 4, 5), (6, 7, 8)] covered_quints 126 pair_degrees_one 36
bounds [(7, 30), (8, 48), (9, 72), (10, 102), (11, 140), (12, 186), (13, 241), (14, 306), (15, 382), (16, 470), (17, 570), (18, 684), (19, 812), (20, 955), (21, 1114), (22, 1289), (23, 1482), (24, 1693), (25, 1923), (26, 2173), (27, 2444), (28, 2737), (29, 3052), (30, 3391), (31, 3754), (32, 4142), (33, 4556), (34, 4996), (35, 5464), (36, 5960), (37, 6485), (38, 7040), (39, 7626), (40, 8244), (41, 8894), (42, 9578), (43, 10296), (44, 11049), (45, 11838), (46, 12663), (47, 13526), (48, 14427), (49, 15367), (50, 16347), (51, 17368), (52, 18431), (53, 19536), (54, 20685), (55, 21878), (56, 23116), (57, 24400), (58, 25730), (59, 27108), (60, 28534), (61, 30009), (62, 31534), (63, 33110), (64, 34738)] normalized 17369/20832
```

This receipt is computational and mathematical, not a Lean kernel receipt. The finite bridge can be checked using only SixVertex, SevenFiveCover, Deletion, and SevenFiveRegistered; the density module additionally uses the existing checked RoundedDeletion dependency. The foreground order-ten/order-eleven checks should not be duplicated.
