# Six-sign certificates and the fifteen-point boundary

The three six-sign systems are the H1, H2 and H3 propositions in the canonical reduction with Git blob `6ee7e934cee53abdc36a93a639a413d5b4a1d15b`. Each row refers directly to a clause of the corresponding 35,750-clause system, in its original order, or to a previously proved row. The final row is the empty clause. The unsplit two-sign certificate is recorded separately in this directory.

| Canonical case | Geometric premises used | Learned rows retained | Propagation hints |
| --- | ---: | ---: | ---: |
| H1 | 6,656 | 12,256 | 353,923 |
| H2 | 6,953 | 11,720 | 348,084 |
| H3 | 6,064 | 9,673 | 285,156 |

Set `CADICAL` to the solver distributed with Lean 4.33.1. From this directory, `python core_minimize.py 1 --rounds 16` reproduces H1. Use arguments 2 and 3 for the other two. Each run checks every generated row's unit-propagation argument before recording it. The JSON record names the seed, exact CNF and trace digests. The adjacent Lean source derives the parent and each canonical case from its corresponding finite outcome. This adapter is a conditional mathematical lemma. Native acceptance of a complete solution still requires discharging the finite premise.

Deleting each of the sixteen vertices leaves a satisfiable restriction of every six-sign system. The 48 assignments are in `vertex-restrictions.json`. The independent `python check_restrictions.py` test derives the triple colors from each assignment, checks all increasing four-point packets directly, looks for monochromatic five- and six-sets, and checks that the two prohibited pairs of opposite chains never share endpoints. All 48 colorings have explicit negative five-sets. The indices of the removed vertex retain their positions in the original ordering. Fixed signs involving that vertex disappear from the restricted problem. Run `python delete_vertex.py` to regenerate the assignments.
