# Eight points with three or four distances

Let `A` be eight planar sites and suppose at most one realized distance occurs on at most eight unordered pairs. The pair-count bound then leaves at most four distinct distances. The three-distance case is impossible for eight points. The formal argument proves this with the four-site anchors and their admissible planar extensions.

In the four-distance case the diameter is rare. The other three distances each occur on at least nine pairs, exhausting 27 of the 28 unordered pairs. Consequently the diameter occurs once and each shorter distance, including the shortest, occurs exactly nine times.

Delete each endpoint of the unique diameter in turn. Both resulting seven-point sets have at most three distances. The formal seven-point alternative puts such a set on a circle or forces at least twelve occurrences of the shortest distance. The count of nine rules out the latter case. The circles for the two deletions share six distinct sites, so they coincide. All eight sites lie on this circle, on which the multiplicity of any positive distance is at most eight. This contradicts the shortest-distance count.

The historical result is `Erdos132.DiameterSeparation.two_rare_of_card_eight` at W50 commit `7b0a1f4f2ec0ffd04cf65e0cbe8461c311b33ecd`. Its native receipt covers 75 modules and 414 axiom reports. The exact submission retains 65 modules, packages their declarations in dependency order, and applies the unconditional eight-point theorem after introducing the two spectrum-size hypotheses. Worker commit `6daf3f7fa66e978e589f52f689439345f4cbfc17` contains the 440,600-byte self-contained Lean file. `verification/pack_eight.py` reproduces it from the checksum-bound inputs.

The canonical target is `OMA.R_erdos_132_R1_H1_R2_H3_R1_H2_R1.H1`. The Linux official check is run 48239063433. Independent macOS reconstruction and grading is run 48239339738.
