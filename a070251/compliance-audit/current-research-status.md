# Four positive conjectures about unrelated factorial numbers

## Status and scope

The four positive conjecture groups below have complete Lean proofs. The full certificate `A070251.lean` compiled successfully with Lean 4.33.1. A separately prompted reviewer replayed the exact certificate and audited nine declarations. Six explicit guards used the unchanged canonical product definition; a seventh axiom report checked the complete resolution theorem. Every audited declaration depends on at most `propext`, `Classical.choice`, and `Quot.sound`. The current unmodified official checker also accepted an existing-target compatibility wrapper at 08:44:40 UTC on 2 December 2026. The positive canonical-definition checks finished at 08:49:43 UTC. These are local verification results. The certificate and complete mathematical paper are now public in canonical review issue #182985; registration of the positive targets, a proof pull request, and canonical acceptance remain pending.

The source is Michael De Vlieger's comments dated 15 January 2025 in [OEIS A070251](https://oeis.org/A070251). The prime-support condition refers to [A055932](https://oeis.org/A055932), whose positive integers have prime divisors forming an initial segment of the primes. We found no prior proof of these exact four positive groups in the recorded source, related-entry, all-state PR, and issue checks. This is a scoped literature check, not a guarantee about unpublished or unindexed work.

The claim that 4 is the only powerful value above 1 was already refuted at input 35 by [canonical PR #30401](https://github.com/lefttosolve2/open-math-agents/pull/30401), credited to @rexmhall09. The combined theorem retains that existing result with its credit. It is not counted as new work. The source's informal observation that outputs are “often” in A025487 supplies no quantitative proposition; this work makes no density or asymptotic assertion about it.

The existing proof slot is occupied by that earlier refutation. The problem brief directs genuine answers to the remaining source conjectures to a GitHub issue for review. [Canonical issue #182985](https://github.com/lefttosolve2/open-math-agents/issues/182985) was created on 2 December 2026 at 09:58:37 UTC. Its [complete five-page paper](https://github.com/user-attachments/files/35737383/A070251-complete-proofs.pdf) was added at 10:30:28 UTC and independently read back through the GitHub API. The public proof packet remains byte-for-byte unchanged. See `submission/paper-published.json` for the publication receipt. No new positive proof PR or canonical acceptance is recorded. Historical assignment-queue messages do not themselves establish current submission eligibility; use the current repository rules and actual live service restrictions.

## Current compliance audit

The 2 December 2026 follow-up audit checked the canonical repository at commit `430e492d1fe388c2d9d4b291786bfd428e786a35`. The checker, linter, reference client and catalogues matched their retained copies by Git blob hash. The positive A070251 targets are not separately registered, and the existing ID appears only in `flagged`, so the automated proof and write-up PR routes do not currently accept these four positive results. The public correction/registration issue remains open.

The immutable published proof archive passed all 36 member digests, and the certificate, canonical statement and positive guards match their previously checked hashes. A fresh compiler attempt was stopped before Lean executed because another worker held the selected runtime's exclusive lock. The earlier successful exact-byte replay and positive type/axiom checks remain the compiler evidence; the new integrity audit is not represented as another compiler pass. See `verification/compliance-20261202/receipt.json`.

## Definitions and results

For a positive integer $n$, let

$$
S(n)=\{k:1\le k\le n,\ \gcd(k,n)>1,\ k\nmid n\},
\qquad A(n)=\prod_{k\in S(n)}k.
$$

The endpoint $k=n$ never belongs to $S(n)$, so this agrees with the source's strict upper bound. For positive $k$, the source's condition $1<\gcd(k,n)<k$ is equivalent to a nontrivial common divisor and $k\nmid n$. The Lean definition also gives the harmless empty-product extension $A(0)=1$.

| Source claim | Result | Main Lean theorem |
| --- | --- | --- |
| Squarefree values above 1 | The only such value is 6, and $A(8)=A(9)=6$. | `squarefree_clause`, `a_eight`, `a_nine`, `six_squarefree` |
| Divisibility by a composite input | If $n>9$ is composite and is not twice an odd prime, then $n\mid A(n)$. Together with the twice-prime result and prime-input lemma, these conditions are also necessary for $n>9$. | `composite_dvd_unrelated_factorial`, `divisibility_iff` |
| Membership in A055932 | $A(n)>0$, and whenever a prime $p\mid A(n)$, every smaller prime divides $A(n)$. | `prime_support_initial_segment` |
| Inputs $n=2p$, with prime $p>3$ | $\gcd(n,A(n))>1$, $\operatorname{rad}(n)\nmid A(n)$, and $\operatorname{rad}(A(n))\nmid n$. Also $p\nmid A(n)$. | `twice_prime_conjectures` |

Here $\operatorname{rad}(m)$ is the product of the distinct prime divisors of $m$. The formal proof uses Mathlib's standard `UniqueFactorizationMonoid.radical`.

## Proofs

### A common factor lemma

Suppose $d\ge2$, $d\mid n$, $d\mid x$, and $n/2<x<n$. Then $x\in S(n)$. Its common divisor with $n$ is at least $d$. A proper positive divisor of $n$ cannot exceed $n/2$, so $x\nmid n$.

Consequently, two distinct such factors $x,y\in S(n)$ contribute their product: $xy\mid A(n)$. These are `mem_of_large_factor` and `two_factors_dvd` in the certificate.

### Squarefree values

Write $n=dm$, where $d\ge2$ and $m\ge5$. The two distinct integers

$$
x=d(m-1),\qquad y=d(m-2)
$$

lie strictly between $n/2$ and $n$, and each shares the divisor $d$ with $n$. They therefore belong to $S(n)$, giving $d^2\mid xy\mid A(n)$. Since $d>1$, the product cannot be squarefree.

Every composite $n>16$ admits such a factorization: choose factors $2\le d\le m$. If $m\le4$, then $n=dm\le16$, a contradiction. The Lean proof chooses the least prime factor as $d$, which supplies the same ordering.

If $n$ is prime, $S(n)$ is empty and $A(n)=1$. For $0\le n\le16$, the kernel checks that $A(n)$ is 1 or 6, or is divisible by 4. It also checks $A(8)=A(9)=6$ and that 6 is squarefree. This proves the stated value classification without extrapolating from a finite search.

### Divisibility by the input

First suppose $n>9$ is composite and is not twice an odd prime. It has a factorization $n=dm$ with both $d,m\ge3$. For odd $n$, any nontrivial factorization has this property. For even $n=2s$, we have $s\ge5$. The excluded case would occur if $s$ were prime. Otherwise write $s=ij$ with $i,j\ge2$; at least one is at least 3. Attach the factor 2 to the other one to obtain the desired factorization of $n$.

If $d\ne m$, the distinct integers $n-d=d(m-1)$ and $n-m=m(d-1)$ both lie between $n/2$ and $n$, so they belong to $S(n)$. Their product is

$$
(n-d)(n-m)=dm(m-1)(d-1)=n(m-1)(d-1).
$$

Thus $n\mid A(n)$.

If $d=m\ge5$, apply the square-factor lemma above to get $d^2=n\mid A(n)$. The only remaining equal-factor case is $d=4$, where the kernel checks $16\mid A(16)$. Explicitly, $A(16)=6\cdot10\cdot12\cdot14=10080=16\cdot630$.

Conversely, prime inputs above 1 give $A(n)=1$. If $n=2p$ with prime $p$, a multiple of $p$ in the interval $1\le k\le2p$ is either $p$ or $2p$. Both divide $n$, so neither is an unrelated factor. Primality then gives $p\nmid A(2p)$, hence $2p\nmid A(2p)$. This proves the exact classification for $n>9$.

### No gaps in the prime divisors

Let a prime $p\mid A(n)$. Some $k\in S(n)$ is divisible by $p$. We first exhibit an integer $d\ge2$ such that $d\mid n$ and $pd\le n$.

If $p\mid n$, write $n=pd$. The possibility $d=1$ would force $n=p$, then $p\mid k\le p$ would imply $k=p\mid n$, contradicting $k\in S(n)$. The possibility $d=0$ is excluded by $k\ge1$.

If $p\nmid n$, take $d=\gcd(k,n)>1$. Then $p$ and $d$ are coprime, while both divide $k$. Hence $pd\mid k$, giving $pd\le k\le n$.

Now let $q<p$ be prime. If $q\mid n$, then $n\ge pd\ge2p>2q$. The integer $n-q$ lies above $n/2$, shares the divisor $q$ with $n$, and is an unrelated factor. Thus $q\mid A(n)$.

If $q\nmid n$, take $x=dq$. We have $x<pd\le n$, and $x$ shares the divisor $d$ with $n$. It cannot divide $n$, because that would imply $q\mid n$. Again $x\in S(n)$, so $q\mid A(n)$.

The product is positive because all its factors are positive. Its prime divisors therefore form a finite initial segment of the primes, allowing the empty segment when the value is 1. This is exactly the A055932 condition.

### Twice a prime

Let $n=2p$, with prime $p>3$. The integer 6 belongs to $S(n)$: it shares the factor 2 with $n$, while 3 does not divide $n$. Therefore $2,3\mid A(n)$, so $\gcd(n,A(n))\ge2$.

As established above, $p\nmid A(2p)$. Since $p\mid\operatorname{rad}(2p)$, the radical of the input cannot divide the output. Conversely, $3\mid\operatorname{rad}(A(2p))$ but $3\nmid2p$, so the radical of the output cannot divide the input. The argument proves all three stated relations and their explicit prime witnesses.

## Verification and review

The development pins Lean **4.33.1** (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib **`0df444a360eaa60ab8c11dca51a86af692955474`**. The canonical catalog pins formal-conjectures **`9097e2f90e66d2f6244209cb1c07f7120d17ec53`**. The official checker snapshot is canonical commit **`36a1e5b04e2f550804d200ac54ec3d9ad97cba93`**.

The proof modules and assembled certificate contain no `sorry`, `admit`, `native_decide`, or custom axioms. Small finite certificates use ordinary kernel-checked `decide`. The separately included canonical statement retains its original conjecture placeholder for faithful type comparison; no proof depends on that theorem. Six explicit guards in `PositiveGuards.lean` use the canonical product directly and print their transitive axiom dependencies. A seventh report audits the complete resolution theorem.

| Check | Actual result | Evidence |
| --- | --- | --- |
| Complete standalone certificate | Compiler exit 0 at the reviewed hash | `combined-compile.log` |
| Independent replay and nine declaration audits | Both compiler invocations exit 0; only permitted axioms | `verification/independent/` |
| Canonical product equality and positive source statements | Seven axiom reports; compiler exit 0 | `verification/positive/` |
| Current unmodified official checker | Local verdict `accepted`; exit 0 | `verification/official/` |
| Public review submission and complete paper | Canonical issue #182985 and attached PDF verified | `submission/paper-published.json` |
| Canonical registration, proof PR and merge of the positive claims | Pending; no acceptance claimed | `submission/` |

`review.md` records the independently prompted source comparison and reviewed hashes. Its historical notes distinguish the review time from the later completed compiler runs. The first independent replay used the wrong installation's advisory lock; the incident was recorded and superseded by a fresh successful replay under the selected runtime's correct lock. The final receipt refers to that corrected run. This review and local verification are not independent community acceptance.

`build_certificate.py` deterministically combines the source modules into the portable certificate. [REPRODUCE.md](REPRODUCE.md) supplies the pinned project setup and commands for the certificate and both axiom audits. Those setup commands describe a fresh replay; the retained verification receipts identify the actual checks performed in this session.

The existing canonical theorem is a conjunction containing the already-false powerful-value claim. The official compatibility wrapper disproves that conjunction. Its accepted local verdict does not by itself establish novelty, registration, or canonical acceptance of the positive results. The explicit positive type guards, source review, and eventual canonical review are separate evidence.
