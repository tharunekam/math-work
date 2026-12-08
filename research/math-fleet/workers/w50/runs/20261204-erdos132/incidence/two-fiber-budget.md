# Two occupied fibers: residual internal-label budget

Continuation of d9528dd4c1ea7aebdf65f4086d32ef52a8c23067. The three-fiber rank-one minimum case is already closed in ordinary mathematics there. Here assume exactly two nonempty fibers B,C, with all cross distances in the singleton minimum orbit and every internal distance in the other two orbits. By the two-doubling-orbit theorem b=|B|, c=|C| are each at most nine.

For n=b+c>=11, if one fiber has at most three sites then the other has >=8 and <=9. The verified 5..10 theorem supplies two local rare labels in the larger fiber. A fiber with s<=3 contributes at most choose(s,2)<=s edges of any label, and no cross edge has either higher-orbit label. Thus both local rare labels stay rare globally. Therefore an unresolved two-fiber counterexample must have 4<=b,c<=9.

Let K be the number of distinct physical internal labels (union, not orbit count). There are M=choose(b,2)+choose(c,2) internal edges. Because b,c<=9, M<=4n<4(n+1). Every globally nonrare internal label uses at least n+1 such edges; hence at most three internal labels can be nonrare. If K>=5 the two-rare assertion follows. If K=4, it follows whenever M<3(n+1). An exact finite size enumeration gives the only possible unordered pairs with n>=11 and M>=3(n+1):
(4,9),(5,9),(6,9),(7,8),(7,9),(8,8),(8,9),(9,9).
In addition, K=4 and a globally rare cross label (e.g. when the physical diameter belongs to the cross orbit) already suffice, because at least one internal label is rare by M<4(n+1).

These are necessary restrictions, not an exclusion of all the remaining configurations. The case K<=3 and the eight high-edge-budget pairs at K=4 require physical realization and/or sharper multiplicity arguments. No new canonical submission.
