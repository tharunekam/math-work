# Polynomial tails with integral constant terms

Let the fixed nonempty factor prefix have product P and code C. Suppose that s≥1 primes follow it, each occurring once, and all their decimal place values vary as positive integral powers of an indeterminate X times constants. If all the varying primes are polynomials with integer coefficients, their products and final singleton remain integer polynomials.

The concatenated integer is larger than C times 10^s times the product of the s primes, because each decimal place value exceeds the prime it encodes. Equality with the full product therefore forces P>10^s C, hence P>11 for a nonempty actual prime prefix.

At X=0 every contribution except the last block vanishes, giving P m z=10z+1 for integer constant terms m (the product of all earlier varying primes) and z (the last prime). Consequently (P m−10)z=1. When m≤0 its first factor is at most −10. When m≥1 its first factor is at least two. Neither case is possible over the integers. This works with arbitrary relative growth rates and any number of variable singleton primes. It also applies whenever the indicated constant terms are integral regardless of the other coefficients.

IntegralSingletonPolynomials.lean proves the integer implication and the specialization of an arbitrary polynomial identity with the indicated vanishing remainder. CubeExceptionalTable.lean separately checks 384 mixed-radix rows with the original factor code and arithmetic product. The dedicated workflow compiles these two sources and their small preceding helper modules on the pinned Lean and Mathlib revisions, recording every compiler exit and axiom list.
