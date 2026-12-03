# Sun's Fibonacci-square conjecture A154258

**Result.** The registered Lean proposition matches the stronger assertion of Sun's Conjecture 3.1(i). The reviewed search reports an odd-prime representation for every one of the 4,985,000,000 odd integers from 30,000,001 through 9,999,999,999. I independently audited the algorithm and checked selected outputs with a separate exact candidate verifier. The universal proposition remains open.

## Exact problem and provenance

Take $F_0=0$, $F_1=1$, and $F_{k+2}=F_{k+1}+F_k$. For every integer $n\ge5$, the problem asks for an odd prime $p$ and indices $s,t\ge2$ with
$$
n=p+F_s+F_t^2,\qquad F_s\text{ odd or }F_t\text{ odd}.
$$
The disjunction is inclusive, $s=t$ is permitted, and the ordered indices play different roles. The choice $s,t\ge2$ retains each positive Fibonacci value once. In particular $F_2=1$ is permitted. Sun's explicit definition of $r_2(n)$ on page 8 confirms these conventions. [Sun, *Mixed sums of primes and other terms*, pp. 8–9](https://arxiv.org/pdf/0901.3075#page=8) · [OEIS A154258](https://oeis.org/A154258)

The registered API and the separately retrieved desk agent brief both give this declaration in module `OMAStatements.S_oeis_a154258`, namespace `OMA.S_oeis_a154258`.

```lean
theorem main :
    ∀ n : ℕ, 5 ≤ n → ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n
```

The registry identifies the OMA statement file as `statements/oeis-a154258.lean`. Its `upstreamCommit` value `9097e2f90e66d2f6244209cb1c07f7120d17ec53` identifies the formal-conjectures dependency revision. The OMA repository revision and Git blob for the locally formalized statement remain unverified. The exact proposition above agrees across both registry responses. [Registered problem](https://lefttosolve.com/api/problems/oeis-a154258)

| Source bytes examined | SHA-256 |
|---|---|
| API problem JSON | `18445c1134cc578f81e6e97fcae4c527bcbd35596317ca8afccfe9c926c683bf` |
| Desk agent brief | `e10ccd6419d99e4f4872d71265928bd0b3e7cea3465d56dadc328f08840f9968` |
| Sun's arXiv PDF | `ae837e50fba7667491338548233014d233b98ec15dcf9905fb2a86486796c497` |
| OEIS internal record | `baa2cec1b1576ca3ca76a725b7e27043e93e86b5afb0c8b0005192439943514e` |

Sun's Remark 3.4 reports verification of Conjecture 3.1, including the parity refinement, through $3\times10^7$. It credits McNeil with checking the first assertion through $10^{12}$. When $n$ is even and $p$ odd, $F_s+F_t^2$ is odd, so exactly one of $F_s,F_t$ is odd. Thus McNeil's reported check already covers the strong assertion for those even inputs. For odd $n$, a genuine strong witness requires *both* Fibonacci values odd. The weak assertion also allows both even. Combining those published reports with the reviewed odd-only run covers all $5\le n\le10^{10}$, with the even cases and the early range relying on the reported earlier computations. [Sun, Remark 3.4](https://arxiv.org/pdf/0901.3075#page=9)

## Exhaustive certificate for any one proposed counterexample

Run `python candidate.py check N --save cert.json` and `python candidate.py verify cert.json`. The generator enters every ordered pair having the required Fibonacci parity and $F_s+F_t^2\le N-3$, even when its residual is even. The table stores $s,t,p$ for each such pair and a proper divisor for every distinct composite residual. Repeated residuals point to the same factor proof. A zero divisor entry designates a prime and requires a primality certificate. The verification summary counts distinct ordered witnesses.

For every admissible triple, $p\ge3$ and $F_s,F_t\ge1$, giving $F_s\le N-4$ and $F_t^2\le N-4$. For $k\ge2$, $F_{k+1}=F_k+F_{k-1}>F_k$. The first index exceeding either bound excludes every later index. The generator uses forward recurrence and tests the sum in full integers. The verifier independently computes Fibonacci values by fast doubling, enumerates the squared index first, reconstructs the complete admissible pair map, and checks every residual. Omissions, duplicated pairs, and out-of-range indices cannot verify. The only prime that could violate the odd-prime condition is 2, already excluded by $p\ge3$.

For small prime residues the verifier divides by every integer through the inclusive integer square root. For larger values the generator can use SymPy to find candidate factors and construct certificates. The verifier uses Python's standard library and exact arithmetic throughout. For an order certificate at $p$ it checks a full factorization of $p-1$ into recursively certified prime powers $q^e$. For every distinct $q$ it verifies a witness $a$ satisfying $a^{p-1}\equiv1\pmod p$ and $\gcd(a^{(p-1)/q}-1,p)=1$. Any prime divisor $\ell$ of $p$ would then have $q^e$ dividing the order of $a$ modulo $\ell$ for every $q^e\mid\mid p-1$. Hence $p-1\mid\ell-1$, forcing $\ell=p$. A failed factor search or failed certificate cannot produce a verified classification.

The positive counts for all 46 listed OEIS inputs $5$ through $50$ agree. Deliberate deletion of one pair, substitution of a trivial divisor, and substitution of an incomplete prime-order proof were all rejected. A further test at $N=100000100001$ exercised six recursive order certificates. These checks concern generator and verifier behavior, not the universal conjecture.

## Independent audit of the odd-interval scanner

Reviewed `sun-search/search.cpp`, SHA-256 `edba181bd1b231ae4bcfb64f267ff1e792ccf2e501c5a7e712489f219b5816dd`. The final JSON receipts preserve the raw run statistics and add provenance. Each has 13 statistics identical to the corresponding original one-line log, including both timings. Each also has seven SHA-256 references checked against the scanner source, executable, raw log, audit script and log, sample script, and complete sample output. The receipts record the commands, compiler, exit status, target, date, and interval. The original raw-log files still match the bytes first reviewed.

| Interval | Final JSON receipt and SHA-256 | Raw log and SHA-256 |
|---|---|---|
| 30,000,001 through 1,000,000,000 | `receipt_30m_1b.json` · `b713366680fa78c3b61302ab2a0a43a887d7cd1d4dbcaf028ab614aa6f56f5e7` | `scan_30m_1b.log` · `5fffa5728c370ee9cb7cc2cc743f3b8869acafbc20473ebd59ea67b41ea70479` |
| 1,000,000,001 through 10,000,000,000 | `receipt_1b_10b.json` · `3b94b23aa992779151ea015d91fc48421ed6227da0ef606dc793c5f69a72dfcf` | `scan_1b_10b.log` · `d5c74ecd916dcc46f00a9c280206b15f334688782a6fa04c1734175ac99734b0` |

1. For odd $n$, required pairs consist of odd $F_s$ and odd $F_t$. The scan enumerates those values from $F_2$ once each, allows repeated indices, respects the inclusive prime lower bound 3, and deduplicates equal sums. This deduplication preserves existence.
2. Write $n=2j+1$ and $F_s+F_t^2=2d$. Then $p=2(j-d)+1$ and the shifted prime bit at index $j-d$ tests exactly the needed residual. Negative indices contribute zero. The index for 1 is cleared.
3. The prime sieve enumerates every odd base prime through $\lfloor\sqrt{\mathrm{high}}\rfloor$. It marks odd multiples from each prime square on in index steps equal to the prime. Sieve segments begin on 64-bit boundaries. The last partial word is masked and followed by a zero sentinel. A shifted slice is assembled from the appropriate adjacent words without ever shifting by 64.
4. The external interval includes both endpoints. Half-index iteration starts at $\lfloor(\mathrm{low}\mathbin{\mathrm{OR}}1)/2\rfloor$ and ends just before $\lfloor(\mathrm{high}+1)/2\rfloor$. The last word includes only its valid width. The search removes a bit on its first witness and reports every bit still uncovered. Counters and arithmetic use 64 bits, and Fibonacci evaluation, square guards, additions and shift indices stay in range under the program's $10^{10}$ ceiling.

The two receipts report 485,000,000 odd targets in the first interval and 4,500,000,000 in the second. Both runs report zero uncovered. I compiled the reviewed source separately and compared its full witness output with the exhaustive verifier on 140 additional odd integers, including boundary cases $[5,5]$, the empty odd range $[6,6]$, a sieve segment boundary, and partial 64-bit output slices. Every minimal offset and corresponding prime agreed. I inspected the receipts without independently repeating the two full interval runs.

| Input | Ordered representations | Rank of first valid distinct offset | $F_s+F_t^2$ there | Verified $(p,s,t)$ there |
|---:|---:|---:|---:|---|
| 786,460,885 | 12 | 201 | 2,550,414 | $(783910471,5,17)$ |
| 7,369,247,801 | 18 | 276 | 39,088,170 | $(7330159631,38,2)$ |

These two inputs attain the reported maximum first-offset rank in the respective runs. Their full standalone certificate files are `sample-786460885.json` and `sample-7369247801.json`. Each stores all admissible ordered pairs and every proper composite divisor needed at that input. The independent ordered-pair enumeration gives the two ranks above when distinct legal even offsets are sorted in ascending order.

## What would constitute a disproof

An $N\ge5$ with a verified empty witness set would suffice. A Lean disproof could specialize the universal hypothesis to $N$, derive the two bounded-index inequalities above by monotonicity of `Nat.fib`, and reduce the resulting finite index cases against the certificate. A lookup table of proper divisors for the surviving residuals suffices for kernel-checkable compositeness. Indices with invalid parity or insufficient residual can be eliminated arithmetically. A formal submission would need to establish that the closed finite check covers every bounded index and carry its verified facts into the unbounded statement. No counterexample has been supplied and no purported Lean disproof was compiled.
