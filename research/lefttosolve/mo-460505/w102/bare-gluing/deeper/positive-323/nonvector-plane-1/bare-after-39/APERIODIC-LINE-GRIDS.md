# Translates of long lines in an aperiodic plane

Let a translation-invariant Steiner triple system on an elementary abelian group of exponent three have closed planes of size 27. Assume distinct planes intersect in at most a line. A plane is aperiodic if no nonzero group translation fixes it. A short line is a coset of a subgroup of order three. A long line is any other design line.

Fix an aperiodic plane P and a long design line A = {a,b,c}. Write T(A) = {x | x+A is contained in P}. Each long line has trivial translation stabilizer. Thus T(A) indexes the distinct translates of A in P without repetition.

For a fixed nonzero difference d = b−a, translation gives a bijection from T(A) to the points y of P for which y+d belongs to P. The bijection sends x to x+a. Conversely the design line on y,y+d is the translate y−a+A, so plane closure puts its third point in P. The image is P intersected with P−d. The two planes are distinct by aperiodicity and their intersection has size 0, 1 or 3. If there are two common points, their full three-point design line is in both planes. In particular a represented long orbit occurs exactly once or exactly three times.

Suppose it occurs three times. Then a+T(A) is the three-point intersection above and is a design line. Hence T(A) itself is a design line. It cannot be a short line. If T(A) were a coset of a group K of order three, then A+T(A) would contain at least two distinct K-cosets, since a long A is not contained in a single K-coset. Translating P by a nonzero element of K would leave all of those at least six points in its intersection with P. This contradicts aperiodicity and the three-point intersection bound.

Write B=T(A). Each element of A translates B into P, since A+B is contained in P. The same counting argument for the long line B gives at most three such translates, hence T(B)=A. Replacing A by A+x replaces B by B−x, so this correspondence is well-defined on translation orbits.

The correspondence has no fixed orbit. If B=A+x, pick distinct a,b in A. The set A+A+x contains 2a+x, a+b+x and 2b+x. These form a complete affine three-point line of direction b−a. Its three points belong to both P and its translate by b−a, so it is the full common design line. On translating this line it follows that every pair with difference b−a lies on a short design line. The original pair a,b lies on the long line A, which contradicts uniqueness.

The nine sums a+b with a in A and b in B are distinct. A repeated sum would exhibit a common directed nonzero difference in A and B. Translating the corresponding ordered pairs to one another would make the two complete design lines translates by uniqueness. This would give a fixed orbit, already excluded. The six lines of this nine-point array are the three rows and three columns. This argument makes no assertion about the other pairs of its nine points.

If s counts short lines of P, u counts long translation orbits occurring once, and g counts the unordered pairs of triply occurring long orbits, then s+u+6g=117. Each short direction can occur on only one short line in P because two distinct parallel affine lines would again give six common points with a nontrivial translate.

This argument applies to any aperiodic plane satisfying the stated incidence assumptions. Its application to the marked plane of rooted specimen 323 requires the separate complete nonzero-period certificate.
