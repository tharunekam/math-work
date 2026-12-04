# Weighted-template size obstruction and exponential packing dichotomy

2026-12-04; written proof, not a solution of Erdős 77. Parent remains open.

Use the exact packing criterion (12)-(14) from PatternBlockPacking.md, with K=k-1, positive residual caps x_i,y_i, W(x,y)=R(x+1,y+1)-1, and template T. The old common-neighborhood clique caps are nonnegative, so every red template clique J satisfies sum_{i in J} x_i <= K; every blue clique satisfies sum y_i <= K.

**Weighted template census.** For positive integers a,b, let A={i:x_i>=a and y_i>=b}. Then

 |A| <= R(floor(K/a)+1, floor(K/b)+1)-1.                 (20)

Indeed a red clique of size r=floor(K/a)+1 in A contributes at least r*a>K, impossible. Similarly a blue clique of size s=floor(K/b)+1 is impossible. Apply the checked exact finite Ramsey threshold to A. This proof also works for any r,s with r*a>K and s*b>K, the form used in the Lean draft. In particular all blocks having both caps at least k/100 number at most the absolute constant C=R(101,101)-1, independent of k or deletion size.

**Exponential packing dichotomy.** Every block of size W(x_i,y_i)>=2^(k/10) has both caps >=k/100 for all sufficiently large k: if x_i<k/100 then y_i<=k-1, and the elementary binomial Ramsey bound gives W(x_i,y_i) <= R(floor(k/100)+1,k) <= binom(k+floor(k/100)-1,floor(k/100)). Its log_2 divided by k has limsup at most (1/100)log_2(101e)<0.1. The color-swapped case is identical. Thus at most C such large blocks exist in ANY admissible template, not merely templates with a bounded number of patterns.

If a putative packing exceeds budget h, then either one large block has size >h/(2C), or the small blocks number >h/(2*2^(k/10)) (weak inequalities also suffice). Otherwise the large-block mass is <=h/2 and the small-block mass <=h/2, a contradiction. For the budget h=R(ceil(.95k),ceil(.95k))-1, the elementary random-coloring bound gives h>=2^(.475k-o(k)), so the second branch demands at least 2^(.375k-o(k)) template vertices. Consequently polynomial-size or even subexponential-size template searches can only fill this deletion budget by finding a single block with capacity of the same exponential order as h. Multiple blocks with an exponential deficit individually cannot recover it through a subexponential-size template. This is a necessary condition, not a proof such a block or a huge small-block template exists. In a critical graph no admissible packing exceeds h in the first place; the dichotomy is a barrier for attempted contradictions, not an assertion of their existence.

**Extra intersection gate for high-red groups.** For any blue template clique J, let Y=sum y_i. For i in J, the red pattern P_i has old red cap <=K-x_i; hence |P_i| <= R(k-x_i,k)-1 by finite Ramsey attainment. The common blue neighborhood of J is the complement of union P_i and has blue cap <=K-Y. Its size is <=R(k-Y,k)-1. Union bound gives

 N-h <= sum_{i in J}(R(k-x_i,k)-1) + R(k-Y,k)-1.        (21)

Symmetric gate for a red clique. If all x_i>=.95k then every pair must be blue (two red caps exceed K), so the whole high-red group satisfies (21), and |J|<=K since all y_i>=1. Along the limsup subsequence used in BalancedPatternObstruction.md with h=o(N), (21) rules out Y>=.95k: the polynomial number of terms R(k-x_i,k), as well as R(k-Y,k), have exponent <=(1/20)log_2(21e)<.3, whereas N has exponent at least .5. This excludes accumulating a near-k opposite cap across arbitrarily many high-red blocks, not just one balanced block. No claim about the size of R(k,.95k) beyond the classical bound. The unresolved alternative is an exponential number of low-capacity blocks with correlated interfaces, or a large asymmetric block that actually meets the budget-scale exponent.

**Lean evidence:** hosted run 47340040325 at exact c40b1047e94d274b3f0595e4fb3aa53cb71a4a53 successfully compiled SpliceCovariance and VertexPatternReplacement with 3 and 5 allowed-axiom audits respectively, no warnings/errors. PatternCapacity failed solely at partition_budget_lower because its namespace was wrong (Erdos77Finite, not Erdos77Deletion); the following error is the unclosed goal. Repair plus (20) draft sent to the same pinned hosted checker. The full asymptotic results and (21) are written only. Prior 14 helper/receipt pairs matched immutable inventory by Git blob IDs; Support receipt inspected and its exact source digest was checked by the hosted runner. No independent subagent capability is available in this session.
