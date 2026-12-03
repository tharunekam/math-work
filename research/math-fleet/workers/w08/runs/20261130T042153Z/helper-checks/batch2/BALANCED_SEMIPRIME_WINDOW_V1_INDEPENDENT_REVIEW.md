# Independent review: balanced semiprime window criterion

**PASS for the frozen complete mathematical source and unchanged offline policy. Actual pinned compilation is pending.**

Source SHA256: `bb04b5d0afdd4c009fd5b5fa0206a495edc464a4fbb8ea51d1feceeb60b7fa04`. Named guard SHA256: `14bcca0758168a83457973ac39af36a56e9dd9621b1fb1e123f89dbd66f5b000`.

The theorem and guard retain the full hypotheses: a positive width, an endpoint at least that width, payment for every small prime on the entire descending product, and simultaneous balanced semiprime representations for every normalized term at the same endpoint.

The local prefix is reviewed here as well as the new window argument. Its high-remainder lemma follows from the exact factorial recurrence; the boundary identity preserves each cofactor carry. The strict corridor provides the required remainders for both prime factors, with all natural subtraction bounds supplied.

For each offset j, the proof uses c=j+1 and recovers the exact endpoint equation. Above the width, the coefficient c contributes no prime valuation and the distinct prime factors contribute either zero or one. Residue isolation ensures a large prime cannot divide two different terms, so the full product valuation is paid. The explicit small-prime premise supplies the remaining primes. Positivity of every term justifies all product factorizations and the final divisibility comparison.

The source preserves the 10,596-byte SemiprimeCarry prefix and includes the 5,514-byte checked BoundaryCarry source exactly once. Only the final window theorem and its named guard are selected: two actual axiom reports are required. Their assembly SHA256 is `2dc976b3daa657f0fea8b00b6975d1f50ddcde177f8feeffbb7c4fb968f1f665`.

This formal candidate proves a conditional full-window criterion. It constructs no simultaneous prime pairs and asserts no width-19 endpoint. The wider ordinary ratio classification is separate from this narrow-corridor theorem. No compiler or catalog result is inferred from the source review.
