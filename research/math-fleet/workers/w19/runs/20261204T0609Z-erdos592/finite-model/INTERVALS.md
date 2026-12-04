# Exact interval criterion for two decorations of one ordered tree

This is an elementary all-length reduction of the geometry in the finite synchronous model. It does not settle the choice of a globally legal three-owner chronology.

## Statement

Fix a linear list of retained owner leaves numbered 0 through N. Each retained leaf belongs to at least one of two marked subsequences. For each pair of consecutive marks in either subsequence, prescribe a height in {1,...,K}. Regard the elementary gaps as positions 1 through N. A consecutive-mark interval with endpoints a<b occupies the gap positions a+1 through b.

The prescribed two profiles have a simultaneous ordered height-K tree realization if and only if the following condition holds:

> No adjacent-mark interval I of one decoration, with required height q, is contained in a marked span of the other decoration whose required maximum height is strictly less than q.

A marked span of the other decoration may contain several consecutive intervals; its required maximum is the maximum of their prescribed heights. The condition is symmetric in the decorations. This is the **nested span criterion**.

## Proof

Necessity follows from monotonicity of interval maxima: if I is contained in J, its endpoint LCA height cannot exceed the endpoint LCA height of J.

For sufficiency, assign to each elementary gap j the number

`g(j) = min { q(I) : j belongs to the consecutive-mark interval I }`,

using K if no prescribed interval covers j. At most one interval from each decoration covers an elementary gap. For an interval I of height q, every g(j) within I is at most q. If their maximum were strictly less than q, every gap of I would therefore lie in an interval of the other decoration of height strictly less than q. Those intervals form a consecutive run, since they partition the other decoration's marked span. Their union contains I and has prescribed maximum below q, contradicting the stated condition. Thus the maximum of g on I is exactly q, as required.

Every finite positive gap word g has an ordered-tree realization. At level h, identify two leaf positions when every intervening elementary gap has value at most h. These equivalence relations are nested as h increases. Their ordered classes form the nodes of a rooted ordered tree, with unary levels inserted when necessary. The least level at which two leaves lie in the same class is exactly the maximum of their intervening gaps. This realizes all prescribed endpoint LCA heights.

## Consequences for search and gluing

1. For a fixed turn-legal chronology, the minimum-active-height assignment is complete: there is no need to search over numerical gap choices. This gives a proof of the greedy maximum-feasible-gap rule used by `height_schedule.py` and `asymmetric_schedule.py`. The all-gap obstruction certificate was deliberately checked without needing this theorem.
2. Every geometric failure of a fixed chronology has a concrete strict inequality witness: an inner interval requiring q and an enclosing opposite-decoration marked span requiring r<q.
3. An elementary gap can be summarized at a fragment boundary by the two pending interval maxima and their required closing heights. This is the local finite interface in `GLUING.md`.
4. Height compatibility depends only on the ordering and equalities of the prescribed height values. Any strictly increasing renaming preserves it. Unused ambient height levels are unnecessary: replacing an elementary gap by the least prescribed height above it, or the largest prescribed height when it is above every prescription, preserves every prescribed interval maximum.

The missing step toward a height-three theorem is a reordering theorem: one must choose a turn-legal chronology with no nested span inversion for all common profiles X and Y. The fact that each failed chronology has one strict inequality does not imply that rejection of all chronologies requires four distinct heights. Proving that implication would be a substantial additional result.

## Constraints from the height-four calibration

The 223 rejected common profiles with six X cuts include 218 cases in which height four occurs at X[2], and five cases in which height four occurs only in Y. The latter all have X=(1,2,3,2,1), with Y equal to one of

`(2,1,1,4), (2,2,1,4), (4,1,1,2), (4,1,2,2), (4,2,2,4)`.

These five cases were independently checked by the all-gap successor-closure routine. Their reachable-set sizes are respectively 1525, 1670, 1608, 1658, and 1964, with no terminal state. Therefore an obstruction normal form cannot require the largest height to occur in X.

Exactly three of the 223 cases have constant Y:

- X=(2,3,4,3,2), Y constantly 1;
- X=(1,3,4,3,1), Y constantly 2;
- X=(1,2,4,2,1), Y constantly 3.

The constant Y height can lie below, between, or above the lower two X heights. It is not enough to examine only an order pattern `h<a<b<c`.

A further proposed shortcut is false at higher height: merely finding the constant Y height among the entries of X does not supply a valid uniform gluing. For example the greedy-complete finite model rejects X=(2,1,3,4,5,4,3,2), Y constantly 1. This example is a diagnostic search result, not part of the independently successor-closed milestone packet. It shows why a flat auxiliary adapter needs compatible surrounding cursors, not just a matching local height.

These observations constrain possible normal-form arguments. They do not establish such an argument or prove the full uniform height-three statement.
