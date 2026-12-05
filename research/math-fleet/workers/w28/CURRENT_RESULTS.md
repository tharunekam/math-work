# w28: verified results and current mathematical gap

Updated 2026-12-05T01:12:00Z. **The full Erdős 50 prize problem remains open in this lane.** No root verifier verdict, publisher-ready marker or upstream root merge is claimed.

| Work | Evidence | Status |
| --- | --- | --- |
| MO 259626, the full registered polynomial-value statement | [Exact proof, verdict and publisher handoff](runs/20261204T1907Z-mo259626), [checker](https://github.com/tharunekam/math-work/actions/runs/47408477812), [intake PR](https://github.com/tharunekam/math-work/pull/169) | Official checker accepted; intake merged. As of the 22:30 UTC upstream check, root file absent and the publisher holds it for another contributor’s [PR 193436](https://github.com/lefttosolve2/open-math-agents/pull/193436). No duplicate filing. |
| Exponent divisibility: every prime of d divides V if 4φ(m)=3m+1=V^d | [Source, exact expected type and raw checker receipt](runs/20261204T2218Z-power-divisors) | Lean 4.33.1, independently guarded and standard axiom audit passed. |
| Unique square-prime parent and bound for each complete squaring chain | [Guarded source and archive](runs/20261204T2233Z-primitive-descent) | Passed; coefficient 25/16, explicit summability. |
| Full primitive-series comparison, including equivalence of finiteness | [Verification folder](runs/20261204T2235Z-primitive-series) and [repaired run](https://github.com/tharunekam/math-work/actions/runs/47441678364) | Accepted in [run 47442677372](https://github.com/tharunekam/math-work/actions/runs/47442677372); exact guard and standard axiom audit passed. [Receipt](runs/20261204T2235Z-primitive-series/checked-47442677372.json). |
| Actual defect-one counts at 3/4 | [Small-prime prefix proof](runs/20261204T1832Z-resume/arithmetic/small-prefix-order-incidence.md) and [independent assessment](runs/20261204T1832Z-resume/arithmetic/independent-review-small-prefix.md) | Reviewed paper proof: summable on every fixed-third-exponent fibre, and jointly when that exponent grows more slowly than the specified power. |
| General real centres | [Fifth-root prime windows](runs/20261204T1832Z-resume/arithmetic/sibling-spacing-prime-transfer.md) and [bounded-offset reduction](runs/20261204T1832Z-resume/arithmetic/uniform-positive-chain-pruning.md) | Reviewed necessary conditions and reductions. Neither implies nonexistence of a positive derivative. |

The fixed-third-exponent result concerns genuine solutions to 4φ(m)−3m=1 with 3m+1=2^Tℓ^b r^c, where ℓ and r are fixed odd primes. For fixed c their count in J≤max(T,b)<2J is O(J^(5/3)log²(2J)). Multiplying by the O(J⁻²) weight and summing dyadic J proves convergence. All candidate exponent triples are not solutions. The unrestricted three-exponent estimate is only O(J^(8/3)log²J), so it cannot be used to claim even this entire defect-one series converges.

For the full root the problem is pointwise: singularity almost everywhere does not rule out a finite positive derivative at a specific point. The work on 3/4 addresses part of a necessary-series calculation at one rational centre. The branch's [continuation](CONTINUATION.md) and [state](STATE.json) distinguish that calculation from the original problem and preserve ownership and the separate publisher handoff.


New paper estimate, 2026-12-05: [thin third-exponent boxes](runs/20261205T0055Z-quotient-incidence/thin-third-exponent-box.md), summable below exponent 1/4; independent review pending. The separately guarded quotient-order helper is submitted, not yet checked.

The sharper [shortest-relation refinement](runs/20261205T0055Z-quotient-incidence/shortest-relation-refinement.md) improves the restricted summable range to below 3/11. Paper result only; independent review pending.

The same 3/11−ε summability corollary holds with any one of the three fixed-base positive exponents thin. Quotient-order helper first check [47458009445](https://github.com/tharunekam/math-work/actions/runs/47458009445) rejected two tactic steps; [failure receipt](runs/20261205T0055Z-quotient-incidence/failed-47458009445.json). The explicit repair is running in [47459113001](https://github.com/tharunekam/math-work/actions/runs/47459113001); neither the helper nor the paper count is yet certified by that run.

**Actual repaired helper verdict:** [run 47459113001](https://github.com/tharunekam/math-work/actions/runs/47459113001) accepted the standalone quotient-order divisibility/cardinality theorem with its independent exact type and the standard three axioms. [Checked receipt](runs/20261205T0055Z-quotient-incidence/checked-47459113001.json). The preceding failure is preserved. The analytic count still awaits independent review, and the registered derivative statement remains open.


## Uniform growing-support count and large-gcd sector (generation 4)

Read `runs/20261205T0124Z-rank3/growing-support-and-gcd.md`. The new paper proof bounds min(ℓ,r)≤2^36 without assuming only five Fermat primes. Tracking log-base constants in the previous reviewed incidence argument gives uniform O(Λ³ J^(5/3) C^(11/9) log²J), hence convergent true weight even when the larger odd base grows, provided R u^(11/9)≤M^(1/3−ε). The checked exponent-radical lemma also gives the complementary sector R≤A M^β, gcd≥M^δ with 3δ>1+β, including balanced large exponents. These are paper deductions awaiting independent review; balanced small-gcd triples and the full derivative remain open. A standalone Lean request checks the finite loss-product/numeric threshold from explicit hypotheses; inspect the actual verdict before crediting it. No root release or publisher handoff.


## Multiple thin coordinates and growing positive defects

`runs/20261205T0124Z-rank3/growing-positive-defects.md` proves on paper that for a fixed finite support of any rank d≥2, the actual positive-defect raw weight converges when the product B* of all exponents outside two chosen coordinates is ≤M^γ, k≤exp(M^κ), and κ+14γ/9<1/3. This works for fixed a,b, does not assume squarefree m, and pays the harmonic sum over k and the deleted log mass of p|k. General k uses fixed-fibre lattice counts, not homogeneous quotient divisibility. Independent review pending; negative defects and the full root remain open. Run 47461930525 is checking the separate finite factor-loss/numeric threshold; pinned input readback, compiler and isolation preflight passed, but no Lean verdict at this checkpoint. Existing PR193436 and proposal189032 remain open and unmerged; the canonical exact-byte read encountered HTTP429, so no bypass/retry or new filing was made.


## Signed defects and shell-sensitive packing (generation 5)

Actual [run 47461930525](https://github.com/tharunekam/math-work/actions/runs/47461930525) passed all three isolated Lean invocations with standard axioms; downloaded ZIP SHA-256 and CRC verified. See `runs/20261205T0124Z-rank3/checked-47461930525.json` and adjacent raw compressed receipt/audit. This certifies the finite numerical helper only.

Read `runs/20261205T0350Z-signed-shell/signed-thin-product.md`: whole-box packing at small subgroup orders cancels Q(K), improving the per-defect B exponent from 14/9 to 11/9 for arbitrary affine k. Absolute prefix gaps extend the result to negative defects at 3/4 and nonsquarefree reduced denominators. At fixed support, signed weight converges for κ+11γ/9<1/3, polynomial defects permit γ<3/11. Paper proof pending independent review. New pinned finite helper request pending; inspect actual verdict. Balanced triples, growing support and full root open. Both upstream PR193436 and proposal189032 remain open/unmerged, exact heads unchanged; no duplicate filing or canonical acceptance claim.


## Checked packing lemma and independent arithmetic review

The signed-shell finite lemma passed all four checks in [run 47476213625](https://github.com/tharunekam/math-work/actions/runs/47476213625). The [checker receipt](runs/20261205T0350Z-signed-shell/checked-47476213625.json) records the three standard axioms and one redundant tactic warning. The [independent paper review](runs/20261205T0350Z-signed-shell/independent-review-signed-shell.md) checked the incidence estimates and found a missing domain specification. The revised theorem states κ,γ≥0. With negative κ the proof gives max(κ,0)+11γ/9<1/3. The equality endpoint and the registered derivative theorem remain open.


## A whole family excluded at unit defect

For any solution of 4φ(m)=3m+1 with 5 dividing 4φ(m), that number has at least four distinct prime divisors. The [paper and exact certificate](runs/20261205T0536Z-fermat-support) exclude all exponent sizes and all choices of the third prime. The independent computation gives the smallest lower bound in the 2,5,7 case. The [neutral-cofactor argument](runs/20261205T0532Z-neutral-cofactor/neutral-cofactor.md) now proves every strict negative crossing misses the neutral core for every rational centre in (0,1), at every defect size.


## All three-prime supports containing 17 excluded

For every solution at unit defect whose N is divisible by 17, N has at least four distinct prime divisors. The [last remaining case](runs/20261205T0536Z-fermat-support/seventeen-residual.md) eliminates the entire {2,7,17} family with exact residue and Euler-product bounds. The [independent review](runs/20261205T0536Z-fermat-support/seventeen-independent-review.md) reproduced all 320 exclusions with direct modular powers. A [separate Fermat-prime estimate](runs/20261205T0536Z-fermat-support/fermat-third-prime-bound.md) bounds any companion prime r<2F+7 for F≥17, with r<F+5 when r≡1 modulo 3. The fixed exponent restriction is absent from these statements.


Lean accepted MathFleet.W28.neutral_cofactor_packet in [run 47485060070](https://github.com/tharunekam/math-work/actions/runs/47485060070). This certifies the cototient square bound, the exact coprime neutral-multiple identity and its prime-and-size equivalence for every positive pair of coefficients under the stated hypotheses.


Lean accepted MathFleet.W28.FiveSupport.five_support_certificate in [run 47485185478](https://github.com/tharunekam/math-work/actions/runs/47485185478). The kernel verifies the finite Euler products, all finite geometric-tail estimates, the numerical exclusions and their contradiction from the Euler comparison for an actual input. The full structural comparison for all m is proved in the accompanying paper.
