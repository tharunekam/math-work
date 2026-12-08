# Level-18 donor deficit refinement

Mathematical handoff sess-20261208-a471af7b70; input commit 2ca2d044456773bc982d8256c03bb5318d86a461. Not Lean-checked. See [prior progression search](../README.md), [stage2 packet](README.md), [DonorBudget](DonorBudget.lean).

In the existing repeated-53 hypotheses, let e=v_53(n), m=262144 or 786432, e/m odd, A=53^262144, N=(A+1)/2 and F=(53^m+1)/2. N divides F in both cases. F is squarefree. Let Q be its prime factors, k=|Q|, s_q=v_53(q+1), S=sum s_q. Existing proofs give k>=2 or k>=4 respectively, and q>=2057*53^s_q.

There is a distinguished p|N with v_2(p-1)=19: every factor of N is 1 mod 524288, and N=524289 mod 1048576. The order of 53 modulo p is exactly 2^19. Euler's criterion gives (53/p)=-1 since (p-1)/2 is 2^18 times an odd integer. Quadratic reciprocity gives (p/53)=-1, so p cannot be -1 mod 53 (a square modulo 53). Thus s_p=0. This prime is in Q even in the triple case.

Separate p from the remaining k-1 factors. For any lower bound P<=p,

    53^m+1 >= 2 P * 2057^(k-1) * 53^S.

If B=2 P*2057^(k-1)>53^(d-1)+1, then S+d<=m: otherwise 53^m+1<=53^S*(53^(d-1)+1)<B*53^S, contradiction. By the existing valuation identity, outside>=e-m+d.

P=524289 gives d=6 and 10 respectively. The archived progression scan through j=1500000000 proves p>786432000000001, so P=786432000000002 gives d=11 and 15. This strengthens the previous +5 and +8. The prior finite scan is reused, not repeated. Neither pure nor triple case is closed.

Exact arithmetic check, command python3 - (exit 0); columns P,k,B,d,53^(d-1)+1,53^d+1:

    524289 2 2156924946 6 418195494 22164361130
    524289 4 9126486520837554 10 3299763591802134 174887470365513050
    786432000000002 2 3235381248000008228 11 174887470365513050 9269035929372191598
    786432000000002 4 13689703670218786814716772 15 1379946262057143768386570 73137151889028619724488158

Reproduce with exact integers:

    for p in [524289, 786432000000002]:
        for k in [2, 4]:
            B = 2*p*2057**(k-1)
            d = next(d for d in range(1,100) if 53**d+1 >= B)
            print(p,k,B,d,53**(d-1)+1,53**d+1)

Next formal scope: distinguished-zero-row variant of DonorBudget.product_bound, then same power-gap argument; Mathlib exact-order and quadratic reciprocity bridge. Stronger thresholds require the progression bound as a hypothesis or a fully checked certificate. No Lean toolchain available in this session; no new compiler/kernel/axiom receipt or registered submission. Scope released.
