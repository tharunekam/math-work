# Direct four-column obstruction

The two modules give a direct proof draft of the sharp upper bound of three for the neighborhood VC dimension of a clean link.

A graph with four shattered columns supplies a row for every singleton and every pair. Matching avoidance and split avoidance force the columns to form a clique. The singleton rows are independent, since an edge between two such rows would form an induced matching with the complementary column pair.

A singleton row is nonadjacent to every pair row containing its column. For the other two singleton rows, partition avoidance forces at least one adjacency to the pair row. Matching avoidance then forces both adjacencies. Thus the incidence of the singleton rows against a pair row is exactly the complement of that pair.

The four pair rows with labels {0,2}, {0,3}, {1,2}, and {1,3} form a clique by matching avoidance. Singleton rows 1 and 0 are independent and have complementary two-element neighborhoods in this clique. These six vertices contradict split avoidance.

The new partition obstruction consists of a four-clique and three independent vertices whose clique neighborhoods are {a}, {b}, and {c,d}. In a clean triple system, the pivot quartets force eighteen nonpivot face values. Splitting on one further face produces two contradictions, with four-set face counts one and four. The proof applies to arbitrary host slots.

The source replay checks every Boolean assignment on each actual quartet used by the Lean draft. It validates eighteen initial implications, five implications in one branch, seven in the other, and both terminal contradictions. Both proof modules were also independently reviewed against their imported tuple predicates.

The modules are registered in helpers.json for native compilation and axiom audits. Lean compilation is pending.
