# Erdős 1052 H1 source review

The frozen source proves the stated bound by exhibiting the natural number 15,682. Its single top-level solution has the type of the canonical H1 declaration. Upstream lint accepted its exact signature and its single import. The complete file still requires a successful official Lean verdict.

The exact proof path is `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H1.R1.H2.R1.H1.lean`. The file contains 175,013 bytes. Its SHA-256 is `552563c2a5f9d3b62f95531c38c10bb7cb08e8f88d8d56d24052f52dc6bbf8e0` and its Git blob is `8051d57f78017acee440ffdb93f5b04b6ac73cf2`. The frozen worker commit is `9c2742ec6d8fc1607fb8e6fc896b6086d9a3047c`. [Worker source](https://github.com/tharunekam/math-work/blob/9c2742ec6d8fc1607fb8e6fc896b6086d9a3047c/research/math-fleet/workers/w35/runs/w35-20261204t1849z/research/final-forest-v2/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H1.R1.H2.R1.H1.lean)

## Statement and cases

Write `m = padicValNat 2 n`. The parent fixes the unitary-perfect predicate, the square-divisor condition on the odd primes, the exact factorization exponent four at 5, the congruence `m % 4 = 2`, the lower bound on m, the listed sieving and exclusion hypotheses, the conditional divisor exclusion, and the eleven-element list. The wrapper receives every hypothesis in the exact canonical order. The statement concludes that m has a uniform upper bound. The proof may leave premises unused. The canonical parent has Git blob `6cec41e37edeaf20107c836a5a1753887fd4a031`. [Pinned parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/63f27075cfded77d0dadcdac59b3e8782c48f667/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H1.R1.H2.R1.lean)

| Divisor q of m | Argument used in the submitted source |
|---:|---|
| 7,321 | Set d = 14,642 and apply the common forest argument. Proper factors 7 and 3 exclude Mersenne primes at d+1 and d+2. |
| 7,561 | The witness 62,316,484,753,152,755,110,085,801 meets the parent’s conditional divisor exclusion. |
| 7,817 | The corresponding witness is 12,173,340,216,125,135,607,557,957. |
| 7,841 | Set d = 15,682. The proper factors are 6,167,864,008,544,327,737 at d+1 and 3 at d+2. |
| 7,873 | Both 13+1 and 307+1 are divisible by 7. The balance makes the two parent primes equal, a contradiction. |
| 8,513 | The same uniqueness property forces 21,013 = 419 through their common successor divisor 7. |
| 8,761 | The forced prime 243,638,567 has its successor divisible by 3². |
| 9,433 | The forced prime 4,517 has its successor divisible by 3². |
| 9,473 | The forced prime 1,482,388,249,878,475,515,955,261 has its successor divisible by 13². |
| 9,497 | The direct witness is 2,098,781,476,672,189,534,162,571,189. |
| 9,833 | The distinct parents 2,715,677,941 and 3,107,183 have successor divisor 19. |

For each direct witness r the audit recomputed `2^(2q) ≡ −1 mod r`, `r ≡ 2 mod 3`, and `r ≢ 0 mod 5`. For every balance case it recomputed the seed divisibility, each forced successor edge, and the final square or collision. Lean’s six previously checked balance helpers carry the primality arguments. The two neighboring Mersenne witnesses need only be proper divisors.

For the two forest cases, q is odd and divides m. The canonical congruence lemma gives `m % (2d) = d` for `d = 2q`, hence `2^d + 1 ∣ 2^m + 1`. Under the contrary supposition `m > 15682`, both choices have `d < m`. If `m < 2d`, its remainder modulo 2d would be m, forcing m = d. Thus `2d ≤ m`. The seed is divisible by 5 since both exact seed residues modulo 25 are 5.

The three-seed partition separates the known coefficient 626, the seed `2^d+1`, and its complementary factor. The 626 component has forced primes 313, 157, 79. The seed and complementary component divide the remaining three factors of 5, with a seed exponent g between 1 and 3. Exact scalar identities determine the dyadic exponent via `B+2g=d`. For g=1 or g=2, adjoining 3 and 5 to the relevant squarefree configuration produces an abundance ratio inside an excluded interval from Hargrave’s unconditional Theorem A. For g=3, closure and the Mersenne exclusions give a tail upper bound of `(3D+2)/(3D)`, where D=2^d. The required ratio is `(D+1)M/(D(M+1))`, where M=2^m. Cross-multiplication leaves the positive difference `D(M−3D−2)` since D≥4 and M≥D².

## Verification and attribution

The pinned linter accepted the exact V2 file. Earlier Lean receipts accepted the six balance helpers, the three direct arithmetic witnesses, the forest partition’s 23 declarations and both fixed public types, and the conditional gap interface. Lean core separately accepted the original 2,821-node Boolean certificate with zero axioms. The conditional interface and the Boolean certificate are components of the final unconditional gap proof. V2 fixes the two witnessed scalar tactic failures and the witnessed tail failure, together with an identical expression in the bridge. Acceptance of the whole source requires the genuine final verdict for these exact bytes. The raw final audit must allow only `propext`, `Classical.choice`, and `Quot.sound`. [Pinned checker](https://github.com/lefttosolve2/open-math-agents/blob/63f27075cfded77d0dadcdac59b3e8782c48f667/tools/check.sh)

The proof credits Mason Hargrave’s v6 source, identifies the adaptations, and includes Apache-2.0’s full text. The archive’s STATEMENT.md licenses Lean and Python sources under Apache-2.0 and prose under CC BY 4.0. The large divisor for the Mersenne number at exponent 15,683 is credited to FactorDB and independently verified by exact arithmetic. [Primary archive](https://doi.org/10.5281/zenodo.24734755)

The assembly and component reviewer authored the wrapper and contributed to several proof bodies. This source review records reproduced checks and their limits. A separate reviewer who wrote no V2 Lean proof or wrapper independently checked the exact type, eleven branches and evidence. The original source review is preserved in `nonauthor-source-review.json`, SHA-256 `c80c7141daf50fd0b46916a4221c0fd330d52a3d9e2c929177692534052023d2`. Its disposition covers static source identity and the eleven-branch wiring. The reviewer assessed the six proof-helper axiom reports and declined to assert a complete official result.
