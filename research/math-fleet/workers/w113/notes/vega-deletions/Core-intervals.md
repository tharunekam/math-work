# Independent sets in the registered modular core

At index $d\ge 2$ the core has $3d-1$ residues. A finite family of core vertices is independent if and only if it fits in a clockwise interval of $d$ consecutive residues. For a nonempty independent family the starting residue can be chosen from that family. A family without repetitions therefore has at most $d$ vertices, and the residues $0,\ldots,d-1$ attain the bound.

Fix an anchor belonging to the family and give each member its clockwise displacement $r$ from the anchor. Independence of the member and the anchor puts $r$ in $[0,d-1]$ or $[2d,3d-2]$. A member in the second range is a backward displacement of $3d-1-r$. If no member is backward, the anchor starts the required interval. Otherwise choose a member with the largest backward displacement. From this new start, every member has clockwise displacement at most $2d-1$. The registered nonedge condition excludes the entire interval $[d,2d-1]$, leaving displacement strictly below $d$.

Conversely, two members of one such interval have ordinary coordinate distance at most $d-1$ after rotation. Their clockwise difference is either below $d$ or at least $2d$, which makes them nonadjacent. Distinct members have distinct offsets, so counting the offsets $0,\ldots,d-1$ gives the cardinal bound. For nonnegative vertex weights the interval characterization also explains why a maximum-weight independent core set can be found by comparing the masses of the $3d-1$ cyclic intervals.

| Lean declaration in `VegaColumns` | Statement |
| --- | --- |
| `registered_core_gap` | The registered modular edge predicate is the clockwise distance test. |
| `independent_core_cyclic_interval` | A nonempty independent family has an interval starting at one of its members. |
| `interval_core_independent`, `core_independent_iff_interval` | Containment and independence imply each other, including for the empty family. |
| `independent_core_cardinality`, `core_independence_number` | The largest cardinality is exactly $d$. |

The Lean module imports the authenticated native column-embedding module. Each of the six printed declarations uses only `propext`, `Classical.choice`, and `Quot.sound`. [Source](CoreIndependentArc.lean) · [Native receipt](native-core-interval.json) · [Raw compiler output](native-core-interval.log)
