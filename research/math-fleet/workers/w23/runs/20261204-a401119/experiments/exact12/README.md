# Degree 12: eight explicit failure certificates

This packet isolates the eight surviving nonstandard classes assigned to the six-point route. It is not a new full numerical census. The separate canonical root, proper-subfield reduction, odd relative descent, unit-orbit cover and positive Bracken–Leander/inverse lower bound belong to the surrounding proof.

Use the primitive thirteenth root ζ in GF(2^12) whose existence is proved separately by exists_phi13_root. It satisfies ζ^12=1+ζ+...+ζ^11. An unsigned word records the coefficients of 1,ζ,...,ζ^11 from low to high. No primitive multiplicative generator for the entire GF(4096) is needed. Addition is XOR. Multiplication convolves the two twelve-coefficient words, adds coefficient 12 to every low coefficient, and folds degrees 13 through 22 onto degrees 0 through 9, since ζ^13=1. The proof of field arithmetic uses only the displayed root relation; every required nonzero difference is independently certified by a product equal to 1.

| Exponent | Shared output | Three starting inputs (the other input in each pair is XOR 1) |
|---:|---:|---|
|59|721|6, 264, 1056|
|89|203|3834, 4084, 3866|
|97|492|258, 3074, 978|
|209|192|260, 2080, 3250|
|307|63|16, 400, 3462|
|341|241|4082, 2926, 118|
|461|720|772, 1090, 2096|
|479|720|130, 272, 544|

Run n12-phi13-witnesses.py to regenerate the sparse inputs, shared output, six full powers, short square-and-multiply chains, and the inverses of all fifteen pairwise differences for each case. A second carryless-polynomial implementation replays all six powers and nonzero-difference inverses. Run n12-generate-phi13-engine.py to produce the symbolic twelve-coordinate evaluator. Run n12-generate-certificate.py to generate the shared powering step and the eight Lean witness proofs. The full receipt depends on subsequently running the exact pinned Lean checker and its axiom guard; artifact generation or Python replay does not by itself provide a Lean receipt.

Each witness theorem gives an embedding of Fin 6 into the canonical derivative fiber set, conditional only on a ring map from GF(2) and the shared root relation. The proof must check 528 local field multiplications for the eight power chains, plus 120 products verifying inverses of pairwise differences. The check uses decide +kernel on small coefficient equalities; it never uses native_decide. Each addition chain expands only one multiplication at a time, so it does not require the kernel to normalize 479 powers of a twelve-variable polynomial directly.

Input and code pins (Git blobs in tharunekam/math-work): witness generator 9e6ded8038d230749f2dac9019af11052088fd00, exact JSON 921d2718b5c0b3c99a2ac5ee5854ef8165ecf8a5, original symbolic arithmetic generator cabab1cabfb09abf0868271880b97ec94da2f8f4, original Lean proof generator cf4e46dbe6819a81214c9f73393e7fcef37afe22, eight individual source rows 04359ea6f93d8b7888bd65ae797463975b4b1cf9. Later diagnostic repairs must be identified by their actual source/receipt hashes.
