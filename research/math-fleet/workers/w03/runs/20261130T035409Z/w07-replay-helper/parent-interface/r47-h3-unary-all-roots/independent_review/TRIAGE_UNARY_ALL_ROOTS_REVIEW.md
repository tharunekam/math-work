# Independent review: all-root unary forest classification

**PASS — ordinary restricted theorem.** I independently reviewed the exact written argument without contributing to its derivation.

The source is `UNARY_FOREST_CLASSIFICATION.md`, SHA256 `7603f0bb0928cc654df0212312474d28ca5e35e21551802696e8ddc140111e5a` (7,109 bytes), bound by manifest `dab93489c27936fd23f9bae678b891689be8b1ee047b686400e8e5a2ce250fa4`. All three packet files and six frozen inputs match their declared hashes.

## Mathematical assessment

The literal successful replay with c=1 supplies the full valuation balance, a finite forest with distinct odd-prime labels, squarefree seed roots, and total 2-adic budget a+1. The proof uses these stronger identities, not merely the earlier cardinality bound.

For even a, every seed prime is 1 modulo 4. A Mersenne leaf is 3 modulo 4, so no tree can consist only of its leaf. Each chain therefore has height h≥1. Its leaf exponent t is prime, its ratio telescopes to 1−2^(1−t)+2^(−h−t), and its budget is h+t. Distinct trees have distinct leaf exponents. None of these arguments bounds the number of trees or their heights.

The finite-product inequality is valid for the stated nonnegative factors. Strictness comes from comparing a finite set of distinct odd exponents with the full positive geometric tail; the empty-family case also satisfies the claimed bound. The tails 1/3 and 1/12 force leaves 3 and 7. Their only possible chains are 5→3 and 13→7 because the next parents would be 9 and 25.

A t=5 chain lowers the total ratio below 1/2. A t=7 chain requires the composite parent 253=11·23. All other exponents lie in the overestimated odd tail starting at 9, whose sum is 1/192. Thus the total ratio exceeds 12415/24576. Any additional chain makes the budget larger than 7; even a then gives a≥8 and ratio at most 257/512. The contradiction gap is exactly 79/24576.

Consequently only the two forced chains remain, their budget is seven, and a=6. The previously frozen literal witness establishes attainment. Its two seed primes 5 and 13 show that B=5 is sharp for this restricted class.

## Independent checks and limits

I checked the registered parent and earlier forest proof, rehashed all six inputs, and independently recomputed the four rational gaps: 29/192, 11/192, 131/8192 and 79/24576. I did not rerun the author checker, replay the existing witness, scan exponents, compile Lean, or access or mutate GitHub.

There is no root-count assumption left. The assumptions c=1, even a, unary trees, and unit nonleaf labels remain essential to this proof. Branching forests, nonunit nonleaf labels and general cores remain outside its conclusion. This is not an unrestricted H3 proof or a kernel acceptance claim.

No material defect or required correction was found.
