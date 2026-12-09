# The six level-24 factors

At dyadic level 24 write $X=53^{2^{24}}$. If $45$ divides the odd multiplier $t$, the six components at indices $1,3,9,5,15,45$ jointly divide $(X^t+1)/2$. Their residues modulo 19 in that order are $12,13,5,15,2,7$.

The proof gives exact polynomial product identities for the normalized triple at indices $1,3,9$ and the triple at indices $5,15,45$. It derives the six residue values from $X-1\equiv3\pmod{19}$ and uses odd-exponent divisibility to lift the product to the full component. [Level24ThreeFactors.lean](../../../../../../lemmas/Level24ThreeFactors.lean).

Lean 4.33.1 compiled the seven public declarations and `leanchecker` accepted the result. The receipt includes the audit source, imported component hash, and every named axiom report. [Verification receipt](three-factors-kernel.json).
