# Harmonic averaging on a dyadic window for Erdős 142

The target is the first hypothesis of reduction R9.H1.R2.H2.R1 for the lower variant. The construction gives a progression-free set for every natural scale j. Writing N = 2^j, its reciprocal sum is at least j r_k(N)/(8N). This implies the stated inequality with constant 10.

For m = floor(j/2), the interval from 2^m through N−1 consists of j−m complete dyadic blocks. A block [b, 2b) contains b integers. Each contributes at least 1/(2b), so the block contributes at least 1/2. Summing gives (j−m)/2 ≥ j/4. The empty interval when j = 0 satisfies the same estimate.

Apply the weighted-translate lemma to an extremal progression-free subset of [0,N), with weight 1/n when n ≥ 2^m and zero otherwise. The lemma produces a progression-free B within [0,N) whose weight is at least r_k(N)/(2N) times the total weight. Intersect B with [2^m,N) to get A. The intersection preserves progression-freeness and its reciprocal sum equals the weighted sum on B. Combining the inequalities proves the claim.

The weighted-translate argument is due to Doğa Özden in commit 9830d2f73134d682567054093e85336b78aebc5f. Cameron Lyons shortened it in commit 17134d926f2b67c938d735e11c0dfe485576634f. The reused upstream source is blob 7cabead5b60bf4ba2199e58294b17cae8488d6df. The dyadic lower bound and its specialization to this window are the contributions of this worker.

The proof depends directly on the canonical reduction blob 40f403318dfe2e031b7c65be18cedf88ff9f2719. The parent reductions are bad53ee4b8b6993ac962377719e639b97fc079d2 and ced6e0cf1d61d9246443ec116ac80d3b20931667. All three and the official checker and catalog are byte-identical at original base bee32f8a421bffbfa8a1d9fb2d7777fee5ed7ee5 and the subsequent upstream main 6bcee1a7f20ed408c1f036c360ab12201e9e7572. The second hypothesis asks for uniform decay of the harmonic mass. It remains logically separate.
