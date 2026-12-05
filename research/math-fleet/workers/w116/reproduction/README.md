# Reproduce the five Lean files for the two-positive-sign Erdős 107 case

Run `python3 reproduce.py /path/to/work-directory` from this directory. Supply `CADICAL=/path/to/cadical` to use the executable from Lean 4.33.1. The program verifies the SHA-256 of @paulogeyer’s parent and the Git blob identity of @bajisci’s chain lemmas and order indexing. It can fetch those two immutable public sources, or accept `--parent` and `--template` local copies. The sibling file is cached in vendor/ after its identity has been checked.

The solver tests the signs of (10,11,12) and (13,14,15) in all four orders. Each candidate reconstructs the SAT input, trims the reverse-unit-propagation certificate, replays the retained implications and decodes the emitted Lean tables against the signs and geometric clauses. The assembly theorem is generated independently from the definition of H2 in the pinned parent. Each of the five resulting files must match the byte count and SHA-256 in manifest.json.

A fresh run on December 5, 2026 reproduced the four proofs and their assembly theorem byte-for-byte. The four proofs totaled 190,778 retained implication hints. Each discharged the conjunction of its two additional signs and the eight H2 signs. The stock Lean verification jobs run separately from this source reconstruction.
