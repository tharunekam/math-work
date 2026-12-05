# Fixed negative powers with odd part at most 255

For every even n ≥ 12 consider x ↦ x^d on GF(2ⁿ), where d is the positive canonical representative of −s modulo 2ⁿ−1, and s is positive with odd part at most 255. A four-uniform permutation in this class is either a Frobenius rotation of the inverse, or the rotation of the Kasami case n=14, odd core s=251. This classification also transports under inverse permutations.

The odd core one gives the inverse function. Odd multiples of three fail to be units in every even dimension. For each of the other 84 odd cores from five through 255, set T=2s−2. The selected-root negative-power curve result and its independently verified finite table force six distinct inputs whenever

    2^(n/2) ≥ 2T²(2T−3)+23.

The archived source is [W104's negative specialization proof and replay](https://github.com/tharunekam/math-work/tree/93bc9e6fbf04d66e098ed5ac9925336149ff752c/research/math-fleet/workers/w104/runs/h4-output-degrees/split-specializations). The uniform geometric statement also follows from the earlier positive-characteristic Fermat-curve descent at 096daea9c177b3605d5c739b05357fe1e10449a1. The code here finishes the exact residuals below the first bound.

There are 1,619 small pairs. Of these, 339 fail the unit condition, and 1,279 have six distinct directly checked inputs sharing a direction-one differential output. The remaining pair is n=14 and s=251. Its positive canonical exponent is 16,132 = 4(2¹²−2⁶+1), a Frobenius rotation of the index-six Kasami exponent. The named family theorem supplies four-uniformity. The inclusion of x=0 and x=1 in the canonical definition is preserved in all direct calculations.

The discovery solves (X+1)^s+X^s = b [X(X+1)]^s over the full field and splits the rational roots into explicit inputs. The independent verifier uses the original positive exponent 2ⁿ−1−s on the complete field, validates irreducibility, checks all six points and regenerates the whole expected residual set. Each witness row uses the same format as the positive certificate, with the second column giving s.

    python3 verify-negative.py negative-255.txt.gz 255
