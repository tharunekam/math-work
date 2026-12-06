# Exact repair distance for four vertex classes

Let a uniform triple system on four labeled vertices have $k$ edges. Replace its vertices by independent classes of sizes $a ≤ b ≤ c ≤ d$. Each base edge lifts to all triples choosing one vertex in each of its three classes. Count each addition or deletion as one edit.

| Base edge count | Minimum edits to eliminate single-edge quartets and tetrahedra | Single-edge quartets in the input |
| --- | ---: | ---: |
| 0, 2, 3 | 0 | 0 |
| 1 | $abc$ | $abcd$ |
| 4 | $abc$ | 0 |

The result permits repairs that split the four classes. For positive class sizes, every transversal of a repaired graph restricts to a clean graph on the four labels. A one-edge or four-edge base must change at least one face on each transversal. The existing weighted transversal bound charges at least the cheapest face, of weight $abc$. Toggling the face opposite a largest class attains that bound. A one-edge quartet upstairs must project injectively to the unique four-set downstairs. If a class is empty, at most three colors occur and the input is already clean.

For positive class sizes and a one-edge or four-edge base, toggling the face opposite any largest class gives an optimal target. These are all the optimal targets. See the [classification proof](notes/four-part-optimal-repairs.md).

## Sharp bounds on edit and quartet counts

For the one-edge base, write $E=abc$, $Q=abcd$ and $n=a+b+c+d$. Then

$
(En-3Q)Q^2 \le E^4, \qquad 27E^4 \le (En-Q)^3 .
$

For positive class sizes the first equality holds exactly when $b=c=d$ and the second exactly when $a=b=c$. To see the lower bound, subtract $d^2(a+b+c-2d)$ from $abc$. The difference is $(d-a)(d-b)c+d(d-c)((d-a)+(d-b))$. For the upper bound, put $x=b-a$ and $y=c-b$. The difference $(a+b+c)^3-27abc$ equals $9a(x^2+xy+y^2)+(2x+y)^3$. Multiplying either difference by $E^3$ gives the corresponding inequality.

The class proportions $(1-3d,d,d,d)$ for $1/4\le d\le1/3$ and $(s,s,s,1-3s)$ for $0\le s\le1/4$ attain the two boundaries for normalized sizes. Rational proportions give finite examples after scaling. These bounds concern four-class hosts.

## Verification

`W390FourPart.lean` derives the lower bound and exact single-edge count. `W390FourPartRepair.lean` constructs an optimal repair, quantifies over competing uniform clean repairs, and covers a missing class. `W390FourPartMinimum.lean` gives a single minimum-distance theorem covering empty classes and the empty host. `W390FourPartEnvelope.lean` gives both polynomial bounds and the two equality constructions. These worker research modules are pending native verification.

Run `node verification/check_four_part_distance.js` from this directory to reproduce `verification/four-part-distance.json`. The calculation builds the exact edit-distance function to the clean graphs on each order through six, checks its shortest-path equations, and compares it with the formula for all 87,376 color-map and four-vertex-template pairs. It includes all 1,048,576 labeled six-vertex graphs and 65,536 six-vertex pullbacks. The same program checks both factorized inequalities and their equality cases on all 214,776 sorted nonnegative integer profiles with total size through 100. The registered H2 submission uses the original 32-module proof.
