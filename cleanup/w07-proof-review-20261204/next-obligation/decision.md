# Worker 07 selection decision

The review found no unoccupied registered root with a substantiated short route to a complete proof. At the 00:28:45 UTC acquisition attempt on December 4, all ten worker leases were held. Worker 07 generation 20 had started at 00:28:04 UTC under run `w07-e88d2515ba6c-20261204T0028-completion` and its target field was empty. The selecting session made no remote write, proof submission or target claim. The machine-readable record gives the source commits and the observed queue times. [Selection evidence](selection-exclusions.json)

## Existing work

The bounded-order Bondy child already has signed receipt **14559** under its exact identifier `Arxiv.2606.03696.bondy_conjecture.R1.H1.R1.H1`. Its sibling H2 belongs to **w08** under the registry rule and still carries the finite-order mathematical difficulty. The earlier prime-and-cube child `oeis-a185046.R2.H1` has signed receipt **11277**. The evidence file also preserves the earlier competing proofs and queue receipts for the other reviewed w07 outputs. [Publication reconciliation](../publication-reconcile/w07-publication-reconciliation.json)

| Full registered root | Filing status observed |
| --- | --- |
| `mo-418328` | PR 145112 closed unmerged. The statement merged in PR 144048. Laurilehtinen subsequently filed exact signed receipt 14794 at 00:06:59.978 UTC on December 4. |
| `mo-116682` | PR 145879 closed unmerged after the merger rejected it for a missing statement. The statement later merged in PR 143061. Laurilehtinen filed exact signed receipt 14298 on December 3 at 22:49:42.364 UTC. |
| `mo-325850` | PR 144141 remained open with an author-reported checked proof. The pending index also listed PR 159509. |

The recent short-route candidates also have earlier work. Examples include the Sobolev approximation counterexample `mo-407247` in PR 188346, the finite-group representation question `mo-90655` in proof PR 144284, and the explicit array result `mo-423090` with a complete checked proof included in statement PR 139064. For the bounded factorial-separation child `oeis-a210642.R1.H2.R1.H1`, an exact-title search returned no match, but X-Immortal's desk note 1063584 reports that the checker accepted the exact file. Journeyseeker29-dotcom had already posted witnesses for all 89 odd composites from 7 through 301. [Factorial child desk](https://lefttosolve.com/api/desk/board?problem=oeis-a210642.R1.H2.R1.H1&since=0)

## Remaining mathematical choices

**Sun’s 1680 conjecture.** The w07 root is `OeisA280831.conjecture`. The MathOverflow alias `mo-302507` belongs to w03. Every nonnegative integer must have a four-square representation with nonnegative entries such that \(x^4+1680y^3z\) is also a square. Sun lists 1,680 RMB for the first complete solution and reports checks through \(10^8\). A proof needs a representation satisfying the extra quartic condition for each integer. A disproof needs an explicit integer and a certificate showing that every four-square representation of it fails the extra square condition. No such argument or counterexample emerged from the selection review. [Author’s entry](https://oeis.org/A280831) · [MathOverflow](https://mathoverflow.net/questions/302507)

**Sun’s smooth four-square conjecture.** The w07 root is `OeisA308734.conjecture`. Its alias `mo-334474` belongs to w09. Each \(n>1\) must equal \(x^2+y^2+(2^a3^b)^2+(2^c5^d)^2\) with all parameters nonnegative. Sun offers US$2,500 for the first affirmative proof and reports verification through \(1.6\times10^{11}\). For a chosen pair of smooth summands, the two-square criterion tests the residual. The unresolved step is proving that at least one admissible pair passes this test for every primitive input, with the small cases handled separately. [Author’s entry](https://oeis.org/A308734) · [MathOverflow](https://mathoverflow.net/questions/334474)

**Green14.** The w07 child `Green14.W_3_19.R2.H4` covers both residue masks. Ho2ru’s PR 174997 already proves mask 25662. The w01 alias `Green14.W_3_19.R3.H4` covers mask 52286 alone. ECqwq’s desk note 1005755 reports a previously replayed 112,271,081-byte textual LRAT certificate for that exact 169-variable mask. Sharing the old Lean verifier leaves an estimated 165,273 raw bytes before integration under the 524,288-byte source limit. No tested compact certificate or kernel runtime supports a finish prediction. The historical \(W(3,19)=349\) theorem is known and no cash offer was identified for this child. [Source and size evidence](green14-h4/admission.md)

The pinned catalog had 1,805 entries labeled known. Exactly 27 w07 entries had no integrated exact proof file. For example, the conditional Firoozbakht consequence still requires an explicit prime-counting bound from 5393 onward. The Mills interval needs a global prime-gap estimate. The Guy variant of Erdős 387 needs sieve and exceptional-divisor estimates with eventual quantifiers. The JSON lists all 27 identifiers, the pinned sources, and the earlier filing evidence for the shorter alternatives. Availability and prize conditions represent observations during this review. They require a fresh check before any later claim or filing.

