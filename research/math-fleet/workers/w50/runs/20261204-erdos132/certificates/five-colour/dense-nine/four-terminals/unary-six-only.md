# Six-site-only tests for the exterior site

The 194 distinct seven-site root and spoke-mask pairs admit 80,190 input rows. Reject an eight-site input only if it contains six sites whose coloured face uses at most four colours and whose normalized word is absent from the complete 47,306-word six-site orbit table. This leaves 145 inputs across 89 root-mask pairs. This variant uses neither a circle bound nor an ordinary colour multiplicity bound at the unary stage.

Combining every pair of surviving inputs along the seven allowed deletion charts gives 446 candidates for the ninth-site pair colour. Exactly 45 have ordinary multiplicities (10,10,10). All 45 contain three distinct sites at the same ordered pair of distances from two distinct centres. The transcript gives their individual geometric witnesses. These totals were recomputed by program. The new Lean core specifies the necessary implication for each unary rejection, including the bound of four colours on the rejected face.

The command `node exceptional_unary_only_six.mjs ../../../models.tsv unary-replayed.json` reconstructs the transcript, SHA-256 `718c0e951f27fcd6368136b752df77e7592bfd451f6f70cc11ff2b8bf0889094`.
