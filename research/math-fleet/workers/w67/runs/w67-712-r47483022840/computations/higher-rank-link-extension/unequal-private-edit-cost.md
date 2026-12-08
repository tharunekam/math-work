# Exact unequal-fibre single-insertion edit cost at all ranks

W67 generation 7. Extends cyclic-private-excursions.md (4a2458f0). This is a structural theorem for the fixed cyclic Sidorenko lower construction, not a new global density lower bound or an exact root proof.

Put m=r-1 and t=k-r. Fix a missing physical r-edge E and its unique start. Number the t outside fibres 0,...,t-1 in cyclic order, with positive integer sizes N_j. The exact minimum number of old edges which must be removed to allow insertion of E, and no other missing edge, is

    min_{0<=j<t} [ N_j + max_{0<=s<=min(m-1,j)}
                      (sum_{h=j-s}^{j-1} N_h - s) ].

The empty suffix has sum zero. This is computable in O(t*m) integer operations and provides both a matching lower bound and a physical deletion witness. It reduces to L at balanced size L, but applies to arbitrary fibre sizes, including when the smallest fibre is not first.

## Reduction to a vertex transversal

By the previous private-excursion theorem, the private k-cliques of E have outside occupancy vectors b, with total t, nonnegative walk increments b_j-1, and every primitive excursion of length <=m. All their added vertices lie outside E's occupied m-window. Inserting E alone creates exactly these potential cliques. Each old edge D which kills a private clique contains at least one vertex outside E (indeed D and E have size r and are distinct); choose one such vertex for each relevant D. Every killed private clique contains the chosen vertex of a killing D. Thus any edge-deletion solution supplies an outside-vertex transversal of no larger cardinality.

Conversely, for a transversal S, discard any vertex not lying in any private witness. Fix v in E. For every x in the remaining S, the edge (E minus v) union {x} is old because it lies in a private witness and is not E. Removing these distinct edges destroys every private witness. The optimum edge-deletion count is therefore exactly the minimum outside-vertex transversal size.

## Feasibility with remaining capacities

For capacities c_j>=0 after removing outside vertices, call a prefix of length a feasible if its slots admit a concatenation of bounded primitive excursions of total length a, selecting no more than c_j vertices in each. The set of feasible prefix lengths is an initial interval: truncate any feasible concatenation at a block boundary or within a primitive block. For an internal truncation to length l', take the earliest l' vertices of that block in colour order. The first l'-1 positions have at least l' available vertices (by strict positivity in the original block); taking the earliest l' retains the required proper prefix inequalities, yielding a shorter primitive block. The zero-length prefix is feasible.

A primitive block of length one ending in slot j is feasible iff c_j>=1. A primitive block of length l>=2 ending there is feasible iff the first l-1 slots of that block have cumulative capacities at least s+1 for every initial segment of length s<=l-1. Necessity follows from the excursion; sufficiency follows by taking the earliest l vertices of those l-1 slots, then zero vertices in slot j. Every proper prefix of length s still has at least s+1 selected vertices.

Consider the last min(m-1,j) slots immediately before j and their cumulative walk of increments c_h-1. There exists a strictly positive suffix walk ending at j-1 iff some suffix sum of increments is positive. The forward implication uses the total of that suffix. For the reverse, choose the LAST minimum among cumulative heights before the terminal height, which is strictly below the terminal height when a positive suffix exists. All subsequent heights are strictly greater than that chosen minimum. This yields an admissible primitive block of length <=m ending in slot j by the preceding paragraph.

Hence a slot j has no feasible ending primitive block exactly when

    c_j=0 and sum_{h=j-s}^{j-1} c_h <= s
                for every 1<=s<=min(m-1,j).

Call such a slot a barrier. A feasible full prefix cannot cross a barrier, by prefix truncation and the need for a last primitive block. Conversely if there are no barriers, induct on prefix length: at every endpoint an ending primitive block exists and its starting prefix is feasible by induction. Concatenate. This proves that a private witness survives iff there are no barriers.

## Minimum barrier cost

Fix j. Creating its barrier requires deleting N_j vertices in that slot, plus at least

    D_j=max_{0<=s<=min(m-1,j)} (sum_{h=j-s}^{j-1} N_h - s)

vertices in the preceding window, since every suffix must have residual size at most its length. This lower bound is attained by deleting D_j vertices from that window starting with the rightmost slot, exhausting each slot before moving left. For a suffix of original size C_s, exactly min(D_j,C_s) of its vertices are removed. Its residual size max(C_s-D_j,0) is at most s by definition. The entire j-slot is removed as well. Thus this explicit removal makes j a barrier at cost N_j+D_j. Conversely any transversal must create some barrier, and its cost is at least that barrier's minimum. Minimize over j to prove the formula and the physical deletion construction.

For positive N and t<=m, the suffix excesses are nondecreasing in suffix length, so the answer simplifies to min_j(sum_{h=0}^j N_h-j)=N_0. For balanced L>=1 the same minimum is L for any t. For m=2 and sizes (3,1,1), the minimum is 1 at j=2, unlike N_0=3; the prefix (3,1) cannot support a length-two primitive ending at slot 2 after removal of its last fibre.

## Exact regression

The companion JS exhaustively enumerates bounded-excursion occupancy vectors and tests survival by comparing each against remaining capacities, independently of the barrier rule. It also searches all subcapacity choices with exact cost pruning, independently of the closed formula, for all positive capacity vectors in {1,2,3} of length <=6 and m=2,...,max(2,t+1). The actual execution receipt records {"status":"passed","scope":"exact finite regression, not Lean","capacities":30948,"feasibilityChecks":30948,"costChecks":6015,"occupancyChecks":13032812,"subcapacityChecks":654515}. This is finite corroboration of the general proof, not an official Lean verdict. Root IN_PROGRESS.
