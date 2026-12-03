# Independent review of the exact Erdős 1052 modular-arithmetic H1

**Source, mathematics and scope review: pass.** The reviewed 1,363-byte candidate has SHA256 `e29e2a62669165159e29c5d45f6166f202debc48dece422af9b9290937bfd52b` and Git blob `f3b875ca2812db3ecba07b31d016f971e7d2857e`. This conclusion is bound to those exact bytes. Compiler elaboration and the actual allowed-axiom audit remain pending.

## Exact statement and sources

The candidate imports the registered reduction module and declares the single theorem `OMA.solution` with the exact type `OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R3.H1`. The parent reduction was independently fetched at commit `8f25765fb90e6a449159638d3082a1cd62b03583`; its recomputed Git blob is `eafb101422076057818db4259acd1a3785e6e857`. The complete comparison to observed main `56874291a02b0ae0984d9e390993087dd65f5ea4` leaves every Erdős 1052 file unchanged.

For every pair of natural numbers p and e, H1 requires both:

1. If p has residue 2 modulo 3 and e is odd, then 3 divides 1 + p^e.
2. If p has residue 1 modulo 3, or p has residue 2 and e is even, then 3 does not divide 1 + p^e.

No primality, positivity or nonzero assumption is present. Both implications and their full conjunction are preserved.

## Mathematical argument

For the first implication, write the odd exponent as 2k+1. The congruence p ≡ 2 modulo 3 implies p² ≡ 1. Thus p^(2k) = (p²)^k has residue 1, and p^(2k+1) has residue 2. Adding one gives residue zero, hence divisibility by 3. The proof performs exactly these equalities with `Nat.pow_mod`, `pow_mul`, `pow_succ`, `Nat.mul_mod` and ordinary numeral normalization, then finishes the residue arithmetic with `omega`.

For the residue-one branch of the second implication, every power p^e has residue 1, including e=0. The expression 1+p^e therefore has residue 2, contradicting the residue-zero consequence of assumed divisibility.

For the even branch, the `Even` witness gives e=k+k; `omega` derives e=2k. The same square-and-power computation gives p^e residue 1. Rewriting the exponent in the assumed divisibility residue again yields a contradiction. The conversion does not require k>0.

The boundary cases are covered by the quantified proof. At e=0, p^e=1 and the sum equals 2, so every applicable nondivisibility conclusion holds; the odd branch has no premise. At p=0, neither allowed base residue holds, so the required implications are vacuous. There is no finite search or bounded substitute for the universal statement.

## Dependencies, attribution and scope

The actual sibling H2 proof at the same immutable commit was independently read and its blob `ab8cabd9ac8480fdfa3430b654f4e2c8ba1a3811` verified. Its `@dogaozden` credit and odd-exponent modular chain match the candidate's explicit attribution. The candidate constructs this argument directly and adds the residue-one and even-exponent branches; it does not invoke an H2 theorem.

No parent conjecture, reduction `main`, H4 assumption, placeholder, additional axiom, `sorry`, `native_decide`, unsafe code, custom metaprogram or shadowed declaration appears in the candidate. The imported H1 unfolds to plain natural arithmetic. Source inspection cannot substitute for the recorded compiler dependency audit, which remains a separate required gate.

This is a formalization of the exact existing elementary arithmetic step. The immediate reduction has four hypotheses; completing H1 still leaves H4 open. No parent subtree or full unitary-perfect-number conjecture is claimed solved. The separate admission report includes the dated main, ownership, PR and conservative automatic-closure checks. No remote mutation was performed by this reviewer.
