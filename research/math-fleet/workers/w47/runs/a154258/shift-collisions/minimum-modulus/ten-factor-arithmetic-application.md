# Arithmetic application of the ten-prime obstruction

The source theorem `A154258.TenFactorProgressions.repeated_witness_above` applies to every odd natural modulus \(M\), every residue \(a\), and every requested bound \(B\). If \(M\) has at most nine distinct prime factors, it constructs \(n>B\) with \(n>450\) and \(n\bmod M=a\bmod M\), together with an odd prime \(p\) and two different ordered pairs \((s,t)\), \((b,u)\) satisfying

\[
n=p+F_s+F_t^2=p+F_b+F_u^2.
\]

Both pairs satisfy the registered index bounds \(1<s,1<t\) and the original admissibility condition that at least one associated Fibonacci number is odd.

The corollary `ten_factors_of_uniform_uniqueness` proves that an odd modulus supporting uniform uniqueness for every appearing odd prime above 450 has at least ten distinct prime factors. `TenFactorOptimality.exactly_ten_factors` combines this lower bound with the existing mixed-parity example to express the sharp factor count. Native compilation of these extensions is pending.

## Concrete collision witnesses

`TenFactorSampleCollisions.lean` records two actual admissible pairs for each of the 255 literal sample values.

| Shift | First pair | Second pair |
| --- | --- | --- |
| 9 | (5,3) | (6,2) |
| 14 | (5,4) | (7,2) |
| 17 | (7,3) | (6,4) |
| 22 | (7,4) | (8,2) |
| 30 | (5,5) | (8,4) |
| 59 | (9,5) | (10,3) |

The remaining rows use \((2t-1,t),(2t,t-2)\) for \(6\le t\le192\), and \((2t-3,t),(2t-1,t-2)\) when \(t\bmod3=1\). The actual table contains 127 even shifts and 128 odd shifts. The finite Lean theorem checks all equalities, distinctness and admissibility directly against `Nat.fib`.

## Unit residue and actual prime witnesses

The finite covering theorem leaves an index \(i\) whose shift \(d_i\) has residue different from \(a\) at every prime divisor of \(M\). The natural residual

\[
r=M(d_i+1)+a-d_i
\]

satisfies \((r+d_i)\bmod M=a\bmod M\) and is coprime to \(M\). A prime dividing both \(r\) and \(M\) would force \(d_i\bmod p=a\bmod p\), contradicting the uncovered index.

The pinned Mathlib theorem `Nat.forall_exists_prime_gt_and_modEq` supplies a prime \(p>\max(B,450)+2\) with \(p\equiv r\pmod M\). Taking \(n=p+d_i\) gives the required input and both stored ordered pairs. The modulus is odd throughout this argument, so all its prime divisors belong to the odd-prime capture theorem and the complete mixed-parity sample is retained.

## Fit with upstream PR 220573

The upstream PR was checked at original head 86e9f04e5a0c3f641c21a162e0dff4abc65cd71d. Its two files retain their original Git blobs.

| File | Git blob |
| --- | --- |
| proofs/WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R2.H2.lean | 986a25b34bac686eb721ba8d58cfa74c86b5d770 |
| reductions/oeis-a154258.R1.H2.R1.H2.R1.lean | 477cf6600da046c1543d55c1a7f18badc7afef40 |

The registered Sun reduction proves the original target from the two universal existence hypotheses H1 and H2, together with the converse `exact_conditions`. H1 asks for a suitable odd residual surviving all small proper divisors for every input above 450. H2 supplies a second surviving residual on the exceptional prime-square translates.

The new arithmetic corollaries establish repeated-witness structure on arithmetic progressions using the ten-factor finite obstruction and Dirichlet's theorem. The registered H1 and H2 existence obligations continue to require their own proofs. The arithmetic application is stored as supporting research under W47, with its native-pending status recorded.

The exact Mathlib source was checked at 0df444a360eaa60ab8c11dca51a86af692955474 in `Mathlib/Data/Nat/PrimeFin.lean` and `Mathlib/NumberTheory/LSeries/PrimesInAP.lean`. It supplies the prime-factor membership criterion and the stated progression-prime theorem.
