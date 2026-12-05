# All small signed rational representatives in every even dimension

Take coprime odd 1<a<b≤31 and n even, n≥12. Assume a and b are units modulo 2ⁿ−1. Among the 44 admissible choices of numerator and denominator before imposing the individual field’s unit condition, the powers represented by either sign of a/b have exactly one four-uniform case. It is n=14, a=5, b=17, with the positive sign. Its exponent is 964=4·241, a Frobenius rotation of a Kasami exponent.

For each negative ratio the geometric bound rules out four-uniformity in all dimensions satisfying 2^(n/2)≥44(ab)³. The proof uses the Fermat-curve triple construction and the earlier negative-rational eventuality theorem. [Geometric bound and descent](https://github.com/tharunekam/math-work/blob/096daea9c177b3605d5c739b05357fe1e10449a1/research/math-fleet/workers/w104/runs/h4-output-degrees/split-specializations/NEGATIVE-RATIONAL-CUBIC.md).

For small fields the bound leaves 1,044 cases. Exactly 419 have a nonunit numerator or denominator. The other 625 are excluded by direct field powers at six distinct inputs. For 609 cases the inputs are reconstructed from three half-field parameters, and 16 have explicitly recorded ambient coordinates. The signed computation includes no further classical exceptions. The other 1,741 small cases, covering the positive sign, and their proof are described in [the positive-ratio result](README.md).

For negative sign the folded expression for the bth power of the differential is the polynomial t^((a+b)/2) H_a(t)^b H_b(t)^a, with t=w+w⁻¹ and x=1/(1+wᵇ). Reconstructing inputs from t uses the same quadratic tower as for positive ratios. The verifier evaluates x using the positive canonical representative of −a/b and tests the actual output on all six inputs. The verification commands below reproduce the two signed classifications.

    python3 verify-splitting.py range31.json
    python3 verify-finite.py range31.json ambient-witnesses.jsonl folded-31.txt.gz
    python3 verify-finite.py negative31.json negative-ambient.jsonl negative-folded-31.txt.gz

Taking reciprocal exponents preserves the result, as does multiplication of either side of a modular ratio by a power of two up to Frobenius orbit. The cases where one odd part is one reduce to bounded positive and negative integer powers, covered in the [sibling integer classification](../fixed-cores-finite/README.md). Thus every qualifying permutation admitting a signed rational representative with both odd parts at most 31 has a named orbit. This coverage is uniform over even n≥12; exponents without such a representative remain in the universal problem.
