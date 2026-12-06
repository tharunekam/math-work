# Sixteen-colour extensions at 334 ordinary triples and at least 87 arcs

Assume 334 ordinary triples on sixteen vertices. Select a vertex whose deletion leaves as many ordinary triples as possible. The established ordinary bound gives at most 275 on the fifteen remaining points. This census excludes 274 and 275 as possible maximum deletion values for an orientation with at least 87 arcs. Deletion averaging forces at least 272. The residual maximum is therefore 272 or 273.

Write I for the old vertices that direct towards the new vertex and O for the old vertices receiving its direction. The sets I and O are disjoint. A new fork forces its ordinary link pair to be absent. The forced pairs consist of every pair from O and, for each i in I, its old outgoing pairs. These families are disjoint because there are no opposite arcs. The full graph has at most 31 exceptional triples, by convexity of the fork count at total outdegree at least 87. The high fifteen-vertex parents require at least 30 holes by the sharp 273–275 census. At most one additional ordinary link pair can therefore be absent beyond the forced pairs. Old ordinary triangles must meet an absent link pair. Each old vertex's remaining capacity is constrained by the minimum ordinary degree of the new vertex. These conditions exhaust the extension.

The native replay begins with the entire ordinary E274 and E275 rosters. Any parent orientation has at least 72 arcs, since one vertex can be incident to at most fifteen arcs. The filter rules out an ordinary parent only when the arc and hole requirements cannot both be met. The direction enumerator returns every orientation with at most 31 holes on every remaining parent; the final step checks all incident choices at the restored vertex. The source rosters and intermediate outputs have SHA-256 hashes in the receipt.

```sh
python verify.py /path/to/ordinary/rosters > replay.json
cmp replay.json receipt.json
```

The receipt records a native finite search. Each number in the histogram key is respectively the parent arc count and exceptional triple count.
