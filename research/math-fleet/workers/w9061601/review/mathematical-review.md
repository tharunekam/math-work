# Mathematical review of A075788 H2

W9061601 reviewed the 51,811-byte W9061600 candidate at `c8c4b2809b3bca11c7431fb5982958e6ad9b784e`. Its SHA-256 is `a4b569dbe6910794e0a29d9f5abb6a703308abfd5a3c22249c2317ea78aecb71`. The registered target at upstream `3631d249884d7a850448a8bce812991e15ab9f21` is `∀ x y : ℕ, x ^ 2 ≠ y ^ 3 + 82`. The candidate declares `OMA.solution` with exactly the registered `H2` type.

**Publication status.** The pinned official checker rejected this revision with exit 1. It reports 18 elaboration errors and 13 warnings. Its axiom printout includes `sorryAx` after those errors. Official lint accepted the file, and a direct Lean JSON replay reproduced all 18 error positions. The mathematical argument below survived independent review. The owner should run the official checker again on the repaired bytes before publication.

## The cubic Thue equation

Writing the cubic order as ℤ[t] with `t³+3t=18`, a resultant calculation reproduces the norm. Substitution of `u−vt` gives `u³+3uv²−18v³`. Polynomial reduction also verifies the adjugate and the real embedding identity. In particular, a norm-one element has an integral inverse in this order. The real embedding identity makes the real value positive. Rescaling by a power of the positive unit or its inverse places its value in `[1/150,150]`. Inverting with the adjugate covers the half below 1. In `[1,150]`, the coefficient estimates reduce to 81 triples. The explicit enumeration finds only `(1,0,0)`. An independent, more generous bound containing this window gives the same result after testing 498,435 integer triples.

For either reciprocal unit `g`, the quadratic coordinate of `gⁿ` is nonzero modulo 29 for `1 ≤ n < 24`. Both 24th powers equal the identity modulo 29. The quadratic digit in `(g²⁴−1)/29` is 7 for the small unit and 22 for the large one. Raising a perturbation of the identity to the 29th power shifts its first nonzero digit up one place. Raising it to an exponent prime to 29 multiplies that digit by an invertible scalar. This gives a nonzero quadratic coordinate for every positive exponent. Independent modular computations reproduced these digits for 20,184 consecutive exponents and 364 additional valuation cases per unit. Thus a norm-one element of the form `u−vt` must have exponent zero and `(u,v)=(1,0)`.

## Integral descent and the two signs

The discriminant identity for oriented bases preserves `B²−AC=82`. Minimizing `|A|` over first columns, then shearing the second column, gives `2|B|≤|A|`. Interchanging the two columns and negating one preserves orientation and gives `|A|≤|C|`. A zero leading coefficient would make 82 a square. If `B²≥82`, then `A²≤B²−82<A²`. In the remaining case `A²≤82`, hence `1≤|A|≤9`.

In ℤ[√82] write `α=x+√82` and let `w,z` be the first and second basis vectors in the source's construction. Its explicit integral polynomial `E` satisfies `w³=αE`. The norm of `α` is `y³`, and the congruence modulo 8 forces `y≠0`. Thus cancellation gives `N(E)=A³`. For a general basis of determinant δ, symbolic reduction gives `conj(w)z=y(B+δ√82)` and `E(B+δ√82)³=A³T`. Specializing at δ=1 supplies the needed divisibility, including for negative `A`. Independent tests on the genuine integer solutions `(x,y)=(±9,−1)` exercised both orientations and both signs of `A`.

For `E=h+k√82`, multiplying both sides of the divisibility identity by a unit preserves divisibility and the absolute norm. If `|k|≥7`, the bound `|h²−82k²|≤729` gives `8|k|<|h|<10|k|`. One of the two reciprocal unit multipliers therefore decreases `|k|`. The finite box at `|k|≤6` gives 36 signed tuples after the norm condition. Its 24 nonunit tuples all have `|A|=9` and all fail imaginary-coordinate divisibility. The 12 other tuples have `|A|=1`. The analogous height decrease for a unit gives three cube classes. The reproduction exercises 1,656 signed descent cases and reconstructs 400 signed unit powers.

For the unweighted cube, its imaginary coordinate `3a²b+82b³` is nonpositive for `b≤0` and at least 82 for `b≥1`, excluding the value 1. With either reciprocal unit multiplier, the coordinate 1 gives the cubic Thue equation already analyzed. The cube root then equals 1, giving `x=9` or `x=−9`. For `x=9`, the equation would say `81=y³+82`, impossible for natural `y`. The second value is excluded by natural `x`. These last steps explain why the signed integral test solutions survive the intermediate argument and disappear at the registered natural-number conclusion.

## Reproduction

Use Python 3 and SymPy 1.14.0 in this directory. Run `python cubic_audit.py` and `python quadratic_audit.py` with assertions enabled. Each script checks the source SHA-256 before reporting results. The JSON beside each script records the results. The sibling `verification/` directory holds the official command, version, pinned dependencies, raw verdict, exit status, stdout, stderr and complete Lean diagnostic.
