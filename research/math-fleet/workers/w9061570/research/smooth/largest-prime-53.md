# Excluding a greatest prime of 53

All positive terminal exponents were bounded by the proved width estimate in the preceding smooth-number search. The unrestricted limit is 15. The terminal digit fixes whether two and five occur in the product, and the tighter support bound excludes exponent 15. The other fourteen exponents were completely enumerated.

The first half of each ascending factorization is indexed by the residue of its product, keeping that product and its exact encoded prefix. Each remaining suffix has product coprime to ten. Its full decimal suffix therefore determines a residue class for the prefix. Both traversals compare every full-width residue match against the complete integer product and encoding. The recursion discards a partial configuration only when even the maximum possible remaining width-to-product gain is insufficient. In the first traversal the ratio decreases with each further positive exponent of every suffix prime at least eleven, permitting an early exit within that prime's options.

Across all rows there are 1,788,643 retained prefixes, 10,170,745 retained suffixes and 2,821 full-width residue matches. None matches the complete equality. The second traversal removed the exponent-loop early exit, changed the residue bucket modulus from a million to ten million, and computed modular inverses by lifting one decimal digit at a time. Its counts matched in every exponent row. A separate check reproduced the existing Python counts for the first exponent at the previous prime 47.

Combined with the complete earlier smooth-number exclusions, every original fixed point must have a greatest prime of at least 59. There is no restriction on the exponents or on the input size in this consequence.
