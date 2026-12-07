# Original signed shortest-word moments at radius 25 for every n ≥ 1341

In the original four-letter graph on SL₂(ℤ/n), let w(A) count literal shortest words ending at A. Distinguish S from S⁻¹, distinguish a word from its cyclic rotations, and distinguish the signed integral matrices W and −W. Among all matrices at distance 25, the total Σw(A) is **447,965,538 for every n≥1341**. The sum of squares Σw(A)² is **2,604,807,853,458** except at the 43 moduli in `first-fold-signed-moments-25.json`. At those levels it increases by exactly the number of length-50 words ending at nonidentity integral matrices W≡I mod n. The file gives the exact finite second moment, rank size and distribution of geodesic counts of those individual relators for each exceptional modulus.

| Level | Signed population | First moment | Second moment | Increment |
| ---: | ---: | ---: | ---: | ---: |
| 1341 | 785,672 | 447,965,538 | 2,604,807,853,458 | 0 |
| 1388 | 785,448 | 447,965,538 | 2,604,815,431,058 | 7,577,600 |
| 1440 | 785,452 | 447,965,538 | 2,604,809,901,458 | 2,048,000 |
| 1658 | 785,572 | 447,965,538 | 2,604,808,365,458 | 512,000 |

The largest increase occurs only at n=1388. The smallest positive increase is 102,400. Each nonexceptional level, including every n≥1659, has the integral population 785,672 and the integral second moment. Different levels with the same rank need not have the same word distribution: 1342 and 1488 each lose 100 signed endpoints, but their second-moment increases are 204,800 and 819,200.

## Proof and checks

The integral projective half-ball enumeration visits 1,028,452 elements and 242,786 primitive bottom rows through 25, with maximal row coordinate 1,549. Its integral direction and divisor comparison recovers every repeated projective class at every n≥1341 (the class and radius proof is at 5768e37ce80c7b756cadce44972ccf98927a9176). There is no collision involving a shorter endpoint. Split each repeated projective class into its actual signed matrix residues and attach the exact integral shortest-word count to every signed representative. No length-25 integral shortest word shortens on reduction. Each finite endpoint count is the sum of the integral counts in its signed class, proving the first-moment identity.

For a signed midpoint class with counts w₁,…,w_s, its excess over the integral second moment is Σ_{i≠j}wᵢwⱼ, counting ordered distinct midpoints. A word to A followed by the inverse of a word to B ends at W=A B⁻¹≡I. Its length is 50, the first possible integral signed principal relation. Conversely every shortest string to such a W splits uniquely at 25, and the two halves give precisely that ordered signed midpoint pair. We group contributions by the complete integral matrix W, verify its modulus, determinant and signed length, and independently calculate its word count from its Euclidean run decomposition. Every individual result agrees with its full weighted midpoint sum. The independent signed word-count formula and the integral second-moment generating function are at commit 46cec5ce588a4ae0f9731cfcc1bde2df5cd94449.

Finally the verifier computes literal, weighted, four-neighbor breadth-first searches through radius 25 on all four finite groups in the table. Each search checks the physical signed layer cardinality, the first moment and the second moment. Run `node verify-first-fold-signed-moments-25.mjs` from this directory to regenerate the JSON.
