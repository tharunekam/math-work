# A sharp eighteen-hole witness at ordinary size 218

The explicit fourteen-point template in witness.txt has 218 ordinary triples, 67 directed pairs, 24 blank pairs and 18 exceptional nonfork triples. It attains the minimum hole count permitted by the complete E218/H≤17 exclusion under at most thirty blank pairs.

The first field of witness.txt records ordinary triple incidence in increasing lexicographic vertex order. The next fourteen fields are decimal outgoing-destination bit masks, with vertices numbered 0 through 13. The direct verifier checks every ordinary triple, every directed pair and all 1,001 four-point subsets. It also checks that the unique addable ordinary triple is {0,6,10}.

The witness was recovered from the 617-type augmentable E218 roster in earlier packet d325430bff0ca3d34c2b4a1eec769a7c4995bb88. The retained roster and the exact witness-producing direction checker are included. Run `python3 verify.py` to check the fixed witness. Compiling witness.c and passing arguments 14,61,18 with the decompressed parents.gz on standard input reproduces the search for a witness.

H18SharpWitness.lean reuses FleetHelpers.MarkedExamples.Core, whose source blob is 7d3947b869fe0052d1e01c36f1d2a9cdb920dd4d. It defines the packed ordinary links and outgoing rows, verifies ordinary tetrahedron avoidance and all orientation counts by ordinary Lean kernel reduction, and proves an existential witness theorem. The three checked theorems depend only on the standard propositional-extensionality axiom. The exact official Lean 4.33.1 invocation and import-source digest are in lean-prepush.json.

The complementary upper-bound packet is the E218/H17 terminal tree 425cd223c08a52c26639787b0d2d4fe2552d1bbe, published with its full native replay at worker commit 6d58c295531b5a5bbdacd83be1ab723b939a19b1. That finite exclusion still has a pending full Lean census formalization. The positive witness itself has passed the Lean kernel.
