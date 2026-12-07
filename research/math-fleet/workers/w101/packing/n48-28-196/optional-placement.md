# N48 coordinate optimization

This experiment continues the seven fixed 28/196 partitions recorded in `CLAIM.json` and `cases.json`. It uses the existing exact coordinate model and independently validates every saved placement.

The first phase permits each complementary oblong to be absent and maximizes occupied area, with the number of placed tiles as a secondary objective. Each board retains containment, non-overlap, both cumulative constraints, and the square-isometry convention for occupied corners. Boundary coverage becomes an upper bound. For each alternating stripe coloring, the difference from the complete board charge is bounded by the number of uncovered cells.

The second phase restores every exact-cover constraint and uses the best validated partial coordinates as solver hints. A successful complete placement must pass the existing checker on all 39,200 cells of the original 48-oblong prefix.

The default exact-search API keeps its original constraints. Native controls exercise the existing 16-square witness, both exact negative fixtures, a partial six-square optimum, duplicate rejection, and the complete-coverage requirement.

A partial placement records coordinates and occupied cells. The registered `mo-314229` theorem still requires a complete partition and a Lean proof. Native results will be retained with their exact source revision.
