# A full mixed-Pell specialization beyond the exact Number coefficient range

The primitive triple \((1,966152881,58340712203844840)\) has exactly three positive square-producing inputs, \(1,20720703,703893960\).

Factor the three pairwise coefficient differences and enumerate squarefree parts \(d_i\mid\prod_{j\ne i}|a_i-a_j|\) with \((a_i,d_i)=1\) and \(d_3=\operatorname{sf}(d_1d_2)\). Good coefficient-prime tests leave sixteen possibilities, and the simultaneous residue sieve leaves eight. On four rows the final two factors agree modulo 1951, but their squarefree parts have nonsquare ratio. Their shared residue must be zero, forcing input \(1935\bmod1951\). At that value the first factor has the wrong square class.

The remaining four rows use the standard single-orbit exponent sieve with coefficients and reductions represented exactly as BigInt. The all-square class uses nine norm orbits of the second pair, and the next three classes each use 5,985 first-pair norm orbits in \(\mathbb Q(\sqrt{966152881})\). The only input in square classes \((2,2,1)\) is 1. The all-square class gives both larger inputs. All admissible exponents are covered by the height bound and modular lifts. The two illustrative arrays named `per` select which valid pair to use. The height calculation uses every pair field and does not require those arrays to evaluate every regulator.

Run `node verify-wide-fiber.mjs`. The verifier checks every listed prime by trial division, multiplies out each factorization with exact integer arithmetic, reconstructs all eight classes and every norm certificate, then evaluates the original products.
