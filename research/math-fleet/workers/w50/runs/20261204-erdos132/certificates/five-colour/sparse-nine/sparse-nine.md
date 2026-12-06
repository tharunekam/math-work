# Sparse edges on nine sites

Three colours must occur at least ten times, so the less frequent of the other two colours marks at most three of the 36 edges. For the eight possible nonempty marked graphs, every maximal independent set has six, seven or eight sites. Every unmarked pair belongs to such a set. The actual four-colour catalogues on these sizes have 111, 36 and 14 templates.

The numerical join indexes every template order by the normalized colours on edges shared with previous independent sets. Its extension preserves those colour names and tries every assignment of previously invisible names. Isolated vertices can be reordered in the first independent set by a global symmetry. Each branch checks the shortfall for the three required heavy colours.

| Marked graph | Candidate assignments |
| --- | ---: |
| One edge | 8 |
| Two adjacent edges | 16 |
| Two disjoint edges | 66 |
| Three-edge star | 0 |
| Four-vertex path | 0 |
| Triangle | 4 |
| Two adjacent edges and a disjoint edge | 458 |
| Three disjoint edges | 3,624 |

Of all 4,176 candidates, 4,032 have two distinct centres with three common points at the same respective two prescribed radii. Of the remaining candidates, 96 contain four-colour pattern 0012313323, and 48 contain 0112221322. Both already occur in the verified four-colour five-site bank. The primary indices are zero-based rows 89 and 133 in alonamit1729/planar-distance-sets, revision f60293a1805d5574a842e128c09d9d1d884dc78c, file seven-distances/certificates/level5.jsonl. The primary L6, L7 and L8 tables at the same revision yield the four-colour templates. The full numerical witness index is 479,136 bytes, SHA-256 ba20b19afb6913825fb1788274454eae7612f3f3a30a3f49e9ed2396d8676a04.

Compile sparse_nine_clique_join.cpp with C++17. Run its executable with arguments `keepers-through-eight.tsv 0 8 results/clique-bad`, creating results first. Run `python check_join_terminals.py seven-distances/certificates/level5.jsonl results results/terminal_certificates.jsonl`. The enhanced source join_geometric.cpp also prunes impossible partial assignments and uses the marked graph automorphisms.

The C++ enumeration and the explicit Python exclusion index are computational evidence. The dedicated Lean job checks each stored terminal witness. Formal exhaustion of the symbolic join and connection to the physical configurations are further obligations.
