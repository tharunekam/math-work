# A304122: complementary source and finite near-cover review

Status: no worker or target ownership has been acquired in this run. This is a paper-level conditional counting criterion, not an executed target search, a new counterexample, a Lean proof, an independent external review, or an accepted contribution.

## Source boundary

- OEIS A304081, https://oeis.org/A304081, still describes the open prize conjecture and reports verification through 20,000,000,000.
- OEIS A304122, https://oeis.org/A304122, specifies the equivalent even and odd branches. The selected scope remains the odd branch.
- Hao Pan, *On the integers not of the form p+2^a+2^b*, https://arxiv.org/abs/0905.3809, proves a result for two powers of the same base.
- Yuchen Ding, Yu-Chen Sun and Lilu Zhao, *An improved lower bound for odd integers not of the form p+2^a+2^b*, https://arxiv.org/abs/2607.05357, July 6, 2026 preprint abstract, improves the lower bound for that same-base form. The abstract does not imply a result for the mixed-base form. Full-text HTML was not retrievable in this run. Do not present either result as a solution of A304122. The classic same-base identity 2^a+2^b = 2^min(a,b)(1+2^|a-b|) is not available for 2^a+5^b.

## Finite near-cover sufficient condition

Let A,B >= 2 and c >= 1 be positive integers, with specified lower exponent bounds. For a finite progression block n = r + k M (k = 0,...,K-1; M,K positive), let X = r + (K-1)M. Assume all block members lie in the permitted domain. Take the set T of distinct shifts s = c(A^a+B^b) <= X-2, including every admissible exponent pair, except shifts soundly excluded by square-divisor witnesses for A^a+B^b. Keeping shifts with unknown squarefreeness is safe; excluding shifts merely suspected of nonsquarefreeness is not. Deduplicate by exact integer shift value only. Every prime representation in the block necessarily uses a shift in T.

For s in T, let g_s = gcd(M,r-s). Define C to be the number of shifts with g_s>1 such that r <= s+g_s <= X and s+g_s is in the block. (Optionally omit g_s known to be composite.) Each such shift can represent at most one block member: if p=n-s is prime then g_s divides p, hence p=g_s. A shift with g_s>1 failing the interval or progression test represents no block member.

For every remaining shift s with g_s=1, let k_s=max(0,ceil((s+2-r)/M)) and L_s=max(0,K-k_s). Choose a finite set P of distinct auxiliary primes not dividing M and put Q=product(P), H=product(q-1 for q in P), with both empty products equal to 1. Any prime residual p=n-s that is not one of P must avoid exactly one residue of k modulo each q in P, because M is invertible modulo q. By CRT, exactly H residues of k modulo Q survive these exclusions. A consecutive interval of L_s integer indices contains at most floor(L_s/Q) H + min(L_s mod Q,H) surviving indices: split it into complete Q-blocks and one remainder with distinct residues. The exceptional residuals p=q contribute at most one index each; let e_s be the count of q in P such that s+q lies in the original progression block (and hence n-s>=2). Then

    B_s = min(L_s, floor(L_s/Q)*H + min(L_s mod Q,H) + e_s)

is a certified upper bound on the number of represented block members contributed by shift s. The count uses upper bounds only, not heuristic prime densities. Thus if

    C + sum(B_s for s in T with g_s=1) < K,

at least K - C - sum B_s members have no prime representation with a permitted squarefree shift. This is a union bound; overlap only helps. One can tighten the remainder term by counting its actual allowed residues, or compute exact unions of all permitted residual masks with the existing segmented verifier. The inequality is sufficient, not necessary; failure does not prove the conjecture or that the family has no counterexample. If the inequality holds, find an explicit missing member and issue a complete divisor certificate for every admissible pair. Do not claim the explicit-counterexample prize merely from an existential count.

### How to use after confirmed ownership

Use an existing CRT or witness-guided solver to minimize the number of shifts with gcd=1 rather than requiring a complete primary cover. Fix the finite block before counting and include all shifts through X-2. Auxiliary primes can reduce the possible representations for the few remaining shifts, even when the chosen primary cover is impossible. Evaluate the bound and then use the segmented exact mask method to find a specific integer and the separate external statement guard to verify it. If the count fails, test the actual masks or refine the block; do not treat the count failure as infeasibility. No target-specific modulus family or block has been searched here.

## Coordination observation

2026-12-02 15:43 CT turn: existing continuation enabled, latest recorded run completed 15:18:40 CT, next scheduled run 15:50 CT at time of query. Remote shared branch read returned e9a5b50615bb36bf3eb11106cc1c91ccba421724; required CURRENT_USER_SCOPE.md fetch at that immutable ref returned HTTP 429 haproxy queue timeout. No further GitHub requests or writes were made after that failure. Current execution environment has neither lean nor lake on PATH and the prior shared-runtime directory is not present. The segmented and external-guard archives are available with the recorded SHA256 values. This review does not advance the ownership or proof checklist. Next gate: current coordinator snapshot and verified lease; no stale writes, no new task, no competing target search.
