# A262982 through one million

The registered target is `OMA.R_oeis_a262982_R2.H1` in canonical reduction `9978534713fde5eeb51e0754aa81841a7fbb9187`. It requires a representation of each integer from 2 through 1,000,000 as a fourth power, the totient of a positive square, and a positive triangular number. Each integer outside the specified fifteen must have two different triples.

YevhenDiachenko0's public predecessor in upstream PR 189775 proves the distinct R1.H1 through 100,000. Its proof source is Git blob `1198072f67898d97e4c418a87d6a3ef1a6581373`. We adapt its arithmetic soundness argument, including explicit same-triangular-coordinate witnesses at 3, 5, and 480. The original project uses Apache License 2.0.

The proof architecture separates explicit totient data, finite fourth-power sums, and the final shift masks. Verify both masks in Lean under the ordinary kernel. Validate coverage independently with ordinary integer arithmetic, then bind the single official proof file to the original stock checker and a fresh public fork. The infinite tail is a different registered proposition.
