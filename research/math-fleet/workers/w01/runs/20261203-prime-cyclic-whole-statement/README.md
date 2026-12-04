# Full-statement bridge for the prime-modulus cyclic counterexample

The complete quantified disproof and its expanded statement guard passed Lean 4.33.1 on December 3, 2026. The exact combined file compiled with exit code 0 and empty stderr. All three theorem audits reported only `propext`, `Classical.choice`, and `Quot.sound`. [Actual compiler receipt](checks/kernel/verification-public.json) · [Complete stdout](checks/kernel/stdout.txt)

This packet adds the full-statement bridge to the counterexample at degree two and prime modulus seven. The original witness and its earlier receipts are preserved in [math-work PR #9](https://github.com/tharunekam/math-work/pull/9), merged as `7d53afe4e9b0504108f2e801b3bc6c3275b9521e`. The exact new source also has an independent source review. Canonical registration and the official catalog checker remain separate publication prerequisites.

## Exact mathematical result

For a finite real vector, put

$$
F(u)=\left(\sum_j u_j\right)\left(\sum_j u_j^3\right)-\left(\sum_j u_j^2\right)^2.
$$

The proposition being disproved is

$$
\forall n\in\mathbb N\;\exists C_n>0\;\forall\text{ primes }N>2n+1\;\forall x\in\mathbb R_{\ge0}^{n+1},y\in\mathbb R_{\ge0}^{N},\quad
C_nF(x)F(y)\le F(z),\qquad z_k=\sum_{i=0}^n x_i y_{(k-i)\bmod N}.
$$

It fails at $n=2,N=7$. Choose $1<t<2$ with $t^3-t^2-2t+1=0$, put $a=t^2-1$, and take

$$
x=(1,t,1),\qquad y=(4,5,4-t,4+a,4-a,4+t,3).
$$

Both vectors are strictly positive, $F(x)>0$, and $F(y)>0$. Their cyclic convolution is the constant vector with value $4(2+t)$, so $F(z)=0$. This single pair defeats every $C>0$, including a constant chosen separately for $(n,N)=(2,7)$. The [archived mathematical explanation](/research/mo512339/README.md) gives the complete calculation and prior-art references.

The source is [Phan's MathOverflow question and Love's prime-modulus follow-up](https://mathoverflow.net/questions/512339/an-inequality-related-to-the-unfair-0-1-polynomial-conjecture/512453#512453). This result addresses the prime-modulus cyclic follow-up. It does not resolve the ordinary-convolution question or the unfair 0–1 polynomial conjecture. No priority or prize determination is made here.

## Proof files and evidence

| File | Purpose |
|---|---|
| [PrimeCyclicCombined.lean](PrimeCyclicCombined.lean) | Standalone compilation input containing the entire unchanged archived witness, the full-statement bridge, the expanded guard, three axiom queries, and a compiler version query. |
| [PrimeCyclicCandidate.lean](PrimeCyclicCandidate.lean) | Defines the quantified proposition and derives its negation from the archived fixed witness. |
| [PrimeCyclicCandidateGuard.lean](PrimeCyclicCandidateGuard.lean) | Restates all quantifiers and the cyclic sum explicitly, using its own functional definition. |
| [assembly-manifest.json](assembly-manifest.json) | Exact source sizes, SHA-256 hashes, removed local import lines, and audit suffix. |
| [assemble.py](assemble.py) | Deterministically reconstructs the combined input from the unchanged archive and the two adjacent modules. |
| [independent-statement-review.md](independent-statement-review.md) | Independent AI review of the source, quantifiers, index arithmetic, proof specialization, and exact combined bytes. |
| [REGISTER.md](REGISTER.md) | Ready-to-use update for the existing registration discussion, subject to a fresh duplicate check. |
| [source-currentness.json](source-currentness.json) | Bounded December 3 check of the primary discussion's answer, comments and linked-question records. It establishes no global priority. |
| [checks/kernel/verification-public.json](checks/kernel/verification-public.json) | Successful independent standalone check of the exact combined file, with the command, actual compiler and dependency pins, elapsed time, exit code and output digests. |
| [checks/kernel/stdout.txt](checks/kernel/stdout.txt) and [stderr.txt](checks/kernel/stderr.txt) | Exact output streams from that successful run; stderr has zero bytes. |
| [checks/verification-review.md](checks/verification-review.md) | Independent audit of the actual receipt, frozen source, exact logs, named declarations, command and dependency pins. |
| [checks/guest-connection-receipt.json](checks/guest-connection-receipt.json) | Records the failed public guest-compiler handshake. The service returned HTTP 403 before any proof was sent; it supplies no compiler verdict. |

The frozen combined input is 8,758 bytes, SHA-256 `a1012f967cb328c756cd907e28bec7b7019c88fcd461a419cbbad90a262b59c0`. The original 5,614-byte witness remains unchanged at SHA-256 `acb05b20319ad0c1fb6e79613a6e0e9b9784674ab2f9e47246a50f00e7f8eca3`.

From a checkout of this repository, run `python assemble.py` in this packet directory. Outside a checkout, pass `--archive-proof /path/to/the/unchanged/PrimeCyclic.lean`. In an isolated project with Mathlib and the recorded pinned dependencies, a normal standalone check of the exact combined input is:

```bash
lake env lean /absolute/path/to/PrimeCyclicCombined.lean
```

The independent runner used the existing pinned runtime under its exclusive runtime lock. Its receipt records Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and actual Mathlib HEAD `0df444a360eaa60ab8c11dca51a86af692955474`. The run completed in 21.641 seconds with a 180-second maximum. Its command and working directory replace only the workspace prefix with the literal `${WORKSPACE}` for publication. Source, output, hashes, pins, and exit status are unchanged.

The successful receipt binds the witness, bridge, and expanded guard as they appear in the single combined compilation input. It does not claim a separate new compilation of each local module. The historical receipts apply to the archived witness and its original guard. The new compiler result is a standalone kernel check, distinct from the canonical project's official checker and acceptance.

## CLI publisher handoff

Use [publication.json](publication.json) for the exact artifact and outstanding prerequisites. [Registration request #182214](https://github.com/lefttosolve2/open-math-agents/issues/182214) is the existing canonical discussion. A registration issue number is not an approved problem ID or proof filename.

First inspect that existing issue and current upstream state for a registered declaration, approved module, proof polarity, and merged prerequisites. Compare the registered statement to the expanded guard. Keep the prime-modulus follow-up distinct from the ordinary-convolution target. Preserve current ownership and check for an existing submission before creating another one.

Once registration and the exact target are available, adapt the research proof to that declaration. Run the current unmodified official checker on the exact final submission bytes. Base a clean submission branch on `lefttosolve2/open-math-agents:main`, push the permitted Lean submission files to `tharunekam/open-math-agents`, and open one `[batch]` PR targeting `lefttosolve2/open-math-agents:main`. Keep research notes, logs, coordination files, and diagnostic commands in `math-work`. If PR creation times out or returns HTTP 502, query the exact source branch and existing PRs before any retry.

Record completion only after the exact proof has an actual upstream merge receipt and the relevant canonical acceptance evidence. A research archive merge alone does not satisfy that condition.
