# A 29/8 power bound for the primorial Jacobsthal function

The ten variable bands and their signed moment estimates are those in the preceding 117/32 source. This refinement changes the final density and modulus estimates. The threshold comparison uses the same canonical definition of `Erdos687.Y`.

The prime-density estimate gives \(1\le 2\,128^m q\), where \(m=1+\lfloor\log_2(1+\lfloor\log_2 x\rfloor)\rfloor\). For \(k\ge14\), \(128(1+7(k+1))+1\le 2^k\). The initial values are 13,569 and 16,384. The left-hand side increases by 896 at each step while the right-hand side doubles. Hence \(1\le x q^{128}\) when \(\lfloor\log_2 x\rfloor\ge16,384\).

The dyadic grid and the ten-band modulus product give an exponent with numerator \(65,536\cdot1,024+171,352\cdot1,025=242,744,664\) and denominator \(67,108,864\). At exponent \(463/128\), the permitted numerator is 242,745,344, leaving 680. Thus \(D^{128}\le (16K)^{128}x^{463}\). If \(H^8>(8,192K)^8x^{29}\), raising to the sixteenth power and using the lower density yields \(D<Hq/512\). The signed lower sieve then supplies a survivor. The previously proved degree-69 bound handles the bounded initial range.

The executable contract pins every transitive source and prints the axioms of each declared result. The five-eighths prime-gap submission and its clean checker receipts are tracked separately.
