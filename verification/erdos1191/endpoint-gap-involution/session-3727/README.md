# An involution on gap labels in the Erdős 1191(i) endpoint reduction

Fix a positive offset h. For a represented gap d, let b(d) be its lower mark. The original consistency hypothesis says that any two distinct marks x < y determine the cell b(y−x) = x. Suppose b(d) and b(d+h) exceed the maximum of b(0), …, b(h). The two lower marks are separated by more than h. Coincident lower marks would give a pair of upper marks separated by h, with lower mark above that same maximum.

If the lower marks increase, put u = b(d+h) − b(d). The four endpoints give b(u) = b(d) and b(u+h) = b(d)+d. If they decrease, put u = b(d) − b(d+h) − h. Then b(u) = b(d+h)+d+h and b(u+h) = b(d+h). In both orientations the two new cells exceed the same cutoff. Applying the operation at u returns d. This gives a genuine involution and an injective map on the entire indicated set of labels.

Its fixed points are the configurations in which the two original gaps meet at a middle mark. Each middle mark supports at most one fixed label per orientation. The two orientations also obey a restriction across middle marks. If a rising fixed triple has middle y, a falling fixed triple cannot have middle y+h. Otherwise their outer endpoint sums coincide. The uniqueness of an increasing pair of marks with a given sum follows directly from the consistency hypothesis.

For a concrete two-element orbit, take the four marks 10, 13, 30, 34, write the smaller endpoint at each of their six positive differences, and zero elsewhere. The differences are distinct, so this defines a consistent code. For h=1 the operation exchanges 3 and 20.

The module imports only Init. Its premise is the literal endpoint-consistency proposition in the registered reduction. The strict compiler, independent kernel replay and named audit of all 13 public theorems passed on Lean 4.33.1. This result constrains codes in the remaining H2 question. Whether their normalized endpoint means can stay bounded above and away from zero remains open.
