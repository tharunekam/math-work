# Singleton columns in the exact residue-cover search

Every prime column partitions the remaining samples by residue. At each search node, when a column is injective on the remaining rows it can cover at most one point, and it can cover any prescribed single point by choosing the corresponding residue. It is therefore equivalent at that node to one more arbitrary wildcard position.

For a noninjective column, branch separately on each residue present at least twice. All remaining singletons can be represented by one branch awarding an additional freely placed wildcard. Any use of that wildcard at a different position is realized or dominated by choosing the actual residue of that position. If that residue occurs several times the actual column only covers more rows. The negative-search implication therefore remains exact. Disallowed residue choices are eliminated by the same integer weighted upper bounds as in the archived reference program.

The independent JavaScript implementation matched exhaustive brute-force enumeration on 1,200 deterministic small random matrices, including positive and negative cases. New conductor-window discoveries continue to replay against the earlier general C++ solver, which branches on the original columns.
