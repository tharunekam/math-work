# No E272 fifteen-set with a high fourteen-point deletion under H21

An E334 sixteen-set carrying at least 89 arcs has at most 31 blank pairs and at most 21 exceptional missing triples. Consequently its induced fourteen-sets need at least 60 arcs and its induced fifteen-sets at least 74, with the same hole bound.

The unconditional rosters contain 34,458 E219 classes and 286 E220 classes. At H21 all E220 classes fail and exactly 1,833 E219 classes pass the needed arc threshold. No E219 class permits H20 even without that arc threshold. From each admissible E219 family we adjoin a minimum-degree vertex to produce every possible E272 fifteen-set with that largest deletion. The 534,113,039 search nodes produced 565,746 labelled children. No child passes H21 and the required 74 arcs. Thus the maximum fourteen-point deletion of any E272 fifteen-set from the E334/A89 case must have exactly 218 ordinary triples. This packet covers only the high-deletion branches.

Run JOBS=3 python3 verify.py. The replay checks every labelled ordinary-child and retained-child digest against the complete extension journal. Rooster completeness is supplied by the previous E219 and E220 ordinary enumeration packets.
