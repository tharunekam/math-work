# Two-hue incidence of congruent segments and the eleven-hue threshold

Normalize in the stable F25 plane with Frobenius conjugation. Mark a collection of occupied digits, each containing a segment of the same positive **physical** length r. Each segment is internal to its digit. Any norm bank connecting two marked digits uses at least two true lengths. If it uses only two, the initial segment directions in both digits are perpendicular to the displacement between the two digits.

Indeed, let u and v denote the two complex half-segment vectors. Their valuations are equal by norm anisotropy and their squared lengths are equal. The midpoint difference w is a unit at first scale: the segment endpoints both reduce to their respective digit, and 2 is a unit. The four true squared distances are |w±u±v|². After subtracting the common term |w|², their first possible nonconstant residue tags are ±a±b, where a and b are the leading projections of u,v on the nonzero residue of w at their common scale. If both are nonzero this set contains at least three elements in F5. If exactly one is nonzero, the two tags split the four points into two rows (or two columns). A budget of two true lengths then forces exact equality within both rows. Subtracting the two resulting equalities gives u perpendicular to v. This is impossible: equal real lengths and orthogonality give v/u=±i, a primitive fourth root of unity in the configuration field. An order prime to five survives reduction, whereas the unit root must satisfy α⁵=α⁻¹ by Frobenius conjugation and therefore has order dividing six. The same pair of row equalities also rules out the one-true-hue case. Both projections must consequently vanish in a two-hue bank.

So, for each marked digit z, all marked neighbors across **any** two-hue bank are on a single residue line through z, the line perpendicular to its fixed selected segment direction. The following necessary finite grade uses only this conclusion. Normalize each support up to translation, nonzero scaling and conjugation in F25. For every subset of its occupied norms proposed as two-hue banks, check the incident low-bank neighbors at every mark for collinearity by a 2×2 determinant. An occupied norm outside that subset needs at least three hues; one inside needs two. Minimize over the compatible subsets. Run `node congruent-segment-low-banks.mjs`.

| Marked digits | Support orbits | Minimum forced across all support orbits | Orbits with minimum at this threshold |
|---:|---:|---:|---:|
|6|169|8|4|
|7|433|8|1|
|8|956|11|64|
|9|1776|11|13|
|10|2817|11|1|
|11|3818|12|3818|

Every size-eight support realizes every norm. The grade shows no two distinct norms can both be two-hue banks on eight marked digits. At eleven marks, every occupied norm has at least three true hues, since not one norm can be a two-hue bank. The results apply to supersets by restriction. For instance, if every repeated deeper digit of a 24-site local configuration contains only diameter edges, disjoint diameter triangles cannot coexist with another diameter edge. A deeper grade on at most fifteen occupied digits therefore contains at least nine disjoint matched digits. It already needs eleven cross distances and cannot be part of a nine-hue local configuration.
