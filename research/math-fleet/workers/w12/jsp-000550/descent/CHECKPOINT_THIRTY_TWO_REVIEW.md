# Checkpoint 32 — complete proper-power coefficient cases through length 48

Parent: 9d87b6c97e7fac0425645e225888d958e2d4d40c. Claim #59 remains open. The original JSP-000550 / Erdős 677 is not solved.

**Theorem (scoped).** For each integer length 3 <= k <= 48, and every reduced positive a<b such that ab divides lcm(1,...,k)/k and b/a=(u/v)^e for some e>1 dividing k, there are no n>=0,m>=n+k with a P_k(m)=b P_k(n). Consequently there is no disjoint equal-LCM pair in these coefficient classes. This statement does not assume a height or displacement cutoff. It does not cover primitive ratios, in particular any of the 22 length-seven ratios.

The earlier theory/POWER_RATIO_DESCENT.md already proves 22 such cases through length 25; C31's twelve terminal classifications partly overlap that result. C32 finishes all 178 admissible proper-power cases through length 48, including 156 beyond length 25 (32 at lengths 26–30, 124 at 31–48). This is not 178 novel results. We did not repeat the primitive length-seven local computations.

## Exact proof and new terminal engine

Let x=2n+k+1, y=2m+k+1 and h=k-1. The polynomial F(z)=product over j=-h,-h+2,...,h of (z+j) equals 2^k P_k(n) at x. By C31's rational polynomial-part argument, each proper-power coefficient case has a proved integer cap B with x<=B. Generate all necessary coefficients by assigning each prime exponent in lcm(1,...,k)/k to at most one of a,b, restricting assigned exponents to multiples of each prime e dividing k. Every admissible power with composite exponent is included by a prime divisor. The separate reciprocal binomial-expansion audit verifies the cap inequalities and candidate list for all 178 cases.

Write y/x=p/q=r in lowest terms, x=dq,y=dp. For the positive offsets J put T=sum(j^2 for j in J)/k, and alpha=(b/a)^(1/k). Pair factors in F and apply AM-GM to the k factors, padding with ones. The quotient (alpha/r)^k is the product of 1+j^2(1-r^-2)/(x^2-j^2), j in J. Applying AM-GM to that product and its reciprocal gives

    0 < alpha-r <= T(r-1/r)/(x^2-h^2)
    alpha-r > T(r-1/r)/x^2.

Thus with V=T(r-1/r)/(alpha-r), V < x^2 <= V+h^2, as in all-length/SCALE_WINDOW.md. Since q<=x<=B, it remains to find all directions q<=B and then all admissible d. For q<2h enumerate every reduced fraction between 1 and a rational upper bound H for alpha. For q>=2h the inequality implies alpha-p/q<C/q^2 with C=ceil(4T(H-1/H)/3). Isolate alpha by integers L,S such that a L^k < b S^k < a (L+1)^k and H=(L+1)/S. For each consecutive dyad Q<=q<=E=min(2Q-1,B), enumerate the outward closed rectangle max(1,L/S-C/Q^2)<=p/q<=H.

Two exact enumerators exhaust the rectangle independently and compare full direction sets. The Stern-Brocot tree starts with adjacent 0/1,1/0; every interior reduced fraction is a unique mediant descendant, with denominator at least the sum of endpoint denominators. When a mediant lies strictly below the lower bound, all left subtrees skipped by the largest possible below-bound jump lie outside the interval. The symmetric right jump applies above the upper bound. A jump with denominator >E leaves no eligible descendants. The second algorithm picks a convergent p0/q0 of L/S, sets t=q0*p-p0*q, enumerates every possible integer t from the four rectangle corners, intersects the two linear inequalities for q, and enumerates q in its necessary residue class modulo q0. This is an independent enumeration, not an assumption that all approximations are convergents. Small-denominator Stern-Brocot results are also compared to exhaustive rational enumeration.

For each candidate direction, enforce parity and x>=k+1. The AM-GM interval bounds d^2 by exact rational root brackets. In the wider cases use monotone binary search; the sign of aF(dp)-bF(dq) crosses at most once since F(dp)/F(dq) is strictly decreasing for dq>h. Independently do full monotone binary search on all parity-compatible 1<=d<=floor(B/q), without scale-window pruning, and compare the exact roots. Check every surviving product equality by direct multiplication and each LCM by exact integer lcm. No floating-point comparisons or numerical root acceptance.

## Executed checks

- 178 independent rational coefficient/cap audits passed.
- 13,373 denominator blocks; 653,145 reduced directions (outward rectangles, including directions subsequently rejected); 225,446 parity-compatible exact scale checks. Both enumeration and both scale methods agree in every case.
- 22 positive increasing product equalities in total, 20 of them actual LCM repeats. All are overlapping. No disjoint product equality.
- Largest globally certified doubled-center cap 635173755320576717810320087666409176823554 (42 digits). The terminal method does not enumerate starts one at a time.
- The twelve C31 terminal results were reproduced exactly. The old 22 case list through k=25 is included as regression coverage. The Stern-Brocot implementation was also compared to brute force on all closed rational intervals [a/5,b/5] with 1<=a<=11,a<=b<=14 and denominator caps 1..19.
- Batch timeouts at 41–48 and 46–48 produced no final JSON; those partial runs were not counted. Re-executed 41–45 and the complete 46–48 list in four chunks of at most seven rows. All successful outputs are concatenated in deterministic length and coefficient order. No external reviewer, Lean kernel, separate research agent, or Magma rank calculation was available in this run; the checks are separate algorithms run by one worker.

## Reproduction

Extract proper-power/c32-replay.tar.gz alongside C31's check.py, complete.py, verify.py. The archive contains exact direction_complete.py, extend_caps.py, audit_extended.py, ledger.tsv and audit-all.log. Run:

    python complete.py > result.json
    python extend_caps.py 31 40 > extended-caps.json
    python extend_caps.py 41 48 > caps41-48.json
    python -c 'import json; from pathlib import Path; rows=sum((json.load(open(f)) for f in ("result.json","extended-caps.json","caps41-48.json")),[]); Path("all-caps.json").write_text(json.dumps(rows,indent=2)+"\n")'
    python audit_extended.py 3 48 all-caps.json
    python direction_complete.py all-caps.json > all-directions.json

For limited execution environments split the last command into disjoint chunks and concatenate the JSON arrays in original order (indent=2, trailing newline). The ledger is the exact tab-separated per-case cap, direction and scale counts, and all starts with an actual-LCM flag. The full raw output includes the exact root bracket and the SHA-256 of the sorted directions in each case. The audit reuses the C31 verifier's reciprocal expansion, not its cap producer.

SHA-256:
    direction_complete.py 908c14afa22bfa40776e0a34bdba02a316c54aa64c39c9ec6a32c9aa1e4591d9
    extend_caps.py c36dca0e61d5c5e6c9d09875ca901728958d76826956eb63e43a12547cf70b43
    audit_extended.py 2312184dfcd0921ced944bff190ac33464f1258d5a694b2edfe0fc2267734c05
    all-caps.json 358134d18a47a4ab95d292b72f0e079552fdfc6feb9e57001b08e90efe6d2cf6
    all-directions.json 80325be03e5e2831ed2fb6e29845fe40d86ff9bef58c8fd848db23066ad3cdea
    ledger.tsv 87f46e45b22ace2c05b07e33f1cd6dfae4bb7f850ff2ee360f1eeee0ac34edd7
    audit-all.log 3c17667f79288429275de41202569db1639aebd9bfa728f734a26aac90ff2922
    c32-replay.tar.gz 9dcb339ec16ba4d386c2b0c5b676b065036d06f2aa43baf77768e965141652e6

Full local reproducibility archive including both raw JSON outputs: SHA-256 962c7a02add92d40a0a89e30fef95a430e40ad924da791e345f23993810d26e1. The compact committed archive preserves exact source and ledger, with deterministic regeneration of raw JSON. The current official Erdős page and formal-conjectures statement remain open. No Justin submission or acceptance is claimed.

Next: prioritize an actual global argument for primitive ratios at k=7 or an all-length argument. Extending the imprimitive enumeration alone will not resolve the original. Preserve the existing claim; if extending this subfamily, begin at k=49, not a rerun of C32. 
