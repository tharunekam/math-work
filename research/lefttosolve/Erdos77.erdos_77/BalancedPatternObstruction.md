# A size obstruction to balanced pattern-block replacement

Written proof, not a solution of Erdős 77. Input 725b22ba57e662318f3475057a225c7e361105f1.

Let C be an actual (k,k)-critical graph of order N=R(k,k)-1. Delete h vertices and let A,D partition its retained vertices. If the red clique cap on A is s-1 and the blue clique cap on D is t-1, then the checked finite Ramsey threshold gives |A| <= R(s,k)-1 and |D| <= R(t,k)-1 (swap colors for the second inequality). Consequently

    N <= h + R(s,k)-1 + R(t,k)-1.                    (18)

This is a necessary size constraint independent of the replacement inequality (1) in VertexPatternReplacement.md. For a balanced residual pattern with u,v >= m-1, take s=t=k-m+1. It must satisfy

    h >= N - 2(R(k-m+1,k)-1).                        (19)

This applies to every individual pattern of every deterministic template, irrespective of the interface colors, so it rules out all template vertices with both capacities >= m-1 whenever (19) fails. It does not rule out unbalanced blocks or templates made of smaller balanced blocks.

## Separated-scale obstruction along a limsup subsequence

Define L = limsup log_2 R(k,k)/k. The elementary random-coloring union bound gives L >= 1/2: for N=floor(2^((k-1)/2)), the expected number of monochromatic k-cliques is at most 2 * N^k * 2^(-k(k-1)/2)/k! <= 2/k! < 1 for k>=3. The classical binomial upper bound gives L <= 2. Choose k_i -> infinity with log_2 R(k_i,k_i)/k_i -> L, and set m_i=ceil(19 k_i/20), h_i=R(m_i,m_i)-1. For every sufficiently small fixed eps>0, eventually

    R(m_i,m_i)/R(k_i,k_i)
    <= 2^((L+eps)m_i - (L-eps)k_i) -> 0,

because (19/20)(L+eps) < L-eps for eps < L/39. In particular the deletion h_i is feasible and exponentially smaller than N_i.

Put a=k_i-m_i. The elementary Ramsey recurrence gives R(a+1,k_i) <= binom(a+k_i-1,a), which is at most (e*(a+k_i-1)/a)^a for a>0. The exponent divided by k_i tends to (1/20)*log_2(21e) < 0.3 < 1/2 <= L. Thus R(k_i-m_i+1,k_i)/N_i -> 0. Equation (19) would require h_i/N_i >= 1-o(1), contradicting h_i/N_i -> 0.

Therefore along a limsup subsequence, for this explicit scale m=ceil(.95k), **no deletion of exactly R(m,m)-1 vertices can create a single pattern with both residual caps at least m-1**, for any critical C or any deletion chosen adversarially. More generally this holds for any constant alpha<1 with (1-alpha) log_2(e*(2-alpha)/(1-alpha)) < L, by the identical proof with m=ceil(alpha*k).

The same proof rules out such patterns if the deletion is o(N_i) instead. This does not establish uniqueness of cluster points or a value for L. It closes the proposed balanced single-pattern selection route in a genuine separated regime without relying on examples from merely locally saturated graphs. The live next question is whether unbalanced residual blocks or smaller balanced blocks can be combined at these scales to fill h_i; (18) is an additional per-pattern necessary condition. No assumption that an optimal partition exists at budget h_i is permitted.

## Formalization and verification

The new partition_budget_lower lemma uses the exact checked Erdos77Deletion.card_le_ramsey_pred from Support, twice, and natural arithmetic. It does not formalize the asymptotic argument. The three pending Lean modules were actually compiled by hosted run 47331396081 at frozen pins: Support passed; the other three failed. The complete diagnostic receipt is archived alongside this note. Repairs: explicit adjacent sum exchanges instead of ambiguous rw; Std.Symm/Std.Irrefl constructors and .irrefl projection; import Mathlib.Tactic.Ring. New checks must pass before promotion. All 28 prior source/receipt blob IDs matched the frozen 42953bd inventory. Key receipt source hashes match STATE. No independent subagent tool was available. Target.lean is untouched.
