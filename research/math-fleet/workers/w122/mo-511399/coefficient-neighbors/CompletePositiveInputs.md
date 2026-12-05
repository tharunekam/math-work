# Complete positive inputs on three five-mark curves

| Coefficients | Every positive integer x with (1+ax)(1+bx)(1+cx) square |
|---|---|
| 1,2,53 | 1, 8, 12, 25, 840 |
| 1,5,26 | 1, 4, 24, 97, 17480760 |
| 1,24,97 | 1, 3, 5, 26, 3480 |

These lists have no upper bound on x. The first and third follow from unconditional quartic Thue calculations on every locally allowed squareclass. The middle curve belongs to the complete Cremona integral-point tables.

For tᵢ∈{a,b,c}, let dᵢ be the positive squarefree part of 1+tᵢx. Every prime of dᵢ divides another linear factor, since the product of all three is a square. The gcd of 1+tᵢx and 1+tⱼx divides tᵢ−tⱼ. Thus dᵢ divides the product of the two differences with tᵢ, is coprime to tᵢ, and d₃ is the squarefree part of d₁d₂. At each finite modulus the three residues 1+tᵢx must be dᵢ times squares at a common x. This reduces the sixteen algebraic possibilities on each curve to the eight in the following table.

| Coefficients | (d₁,d₂,d₃) | Positive inputs |
|---|---|---|
| 1,2,53 | (1,1,1) | 840 |
| | (1,17,17) | 8 |
| | (2,3,6) | 1 |
| | (2,51,102) | none |
| | (13,1,13) | 12 |
| | (13,17,221) | none |
| | (26,3,78) | none |
| | (26,51,1326) | 25 |
| 1,24,97 | (1,1,1) | 3480 |
| | (1,73,73) | 3 |
| | (2,1,2) | 1 |
| | (2,73,146) | none |
| | (3,1,3) | 26 |
| | (3,73,219) | none |
| | (6,1,6) | 5 |
| | (6,73,438) | none |

For each remaining class eliminate the common x and the constant from 1+tᵢx=dᵢUᵢ². This gives a diagonal conic. A point supplied by an original mark or a primitive isotropic vector found by qfsolve parametrizes it. The resulting three integral quadratic forms Fᵢ have common gcd dividing the largest Smith invariant of their coefficient matrix. Also h² divides gcd(b−a,c−a), where h=gcd(U₁,U₂,U₃). Substitution gives a binary quartic equal to one of a finite, explicitly enumerated list of integers. The derivation is given in [CoefficientNeighbors.md](CoefficientNeighbors.md). The 16 classes produce 172 locally allowed right sides and 166 signed quartic solutions before testing primitivity, rescaling and substituting back. Each Thue equation was solved in PARI/GP 2.17.2 with thueinit(F,1), which certifies the result unconditionally. https://pari.math.u-bordeaux.fr/dochtml/html/Polynomials_and_power_series.html

For (1,5,26), taking X=130x+54 and Y=130y gives the minimal elliptic curve 21840f2 with equation Y²=X³−X²−4480X+104272. Filtering the complete integral abscissae by X≡54 modulo 130 gives the middle row. The pinned source and SHA-256 appear in coefficient-neighbor-ledgers.zip, file coefficient-cremona.json. Cremona and Sutherland document the two independent rigorous implementations used for the integral-point tables. https://www.lmfdb.org/knowledge/show/rcs.rigor.ec.q

To repeat the Thue proof, unzip positive-input-census.zip. Install Python 3 with SymPy and provide a PARI/GP 2.17.2 executable at pari-local/gp-2.17. Running check_complete_five.py reconstructs all 16 conics, permitted right sides and complete PARI solutions. The archive contains the conic points, integer form coefficients, signed integral Thue pairs and original square checks.
