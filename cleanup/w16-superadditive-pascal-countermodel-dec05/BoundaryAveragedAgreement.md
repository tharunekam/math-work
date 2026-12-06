# Averaged signed agreement: improved near-conference trace projection

Independent W16 support. This improves the near-saturation hypothesis in BoundaryTraceProjection.md by a factor of 2^t. The theorem is conditional and does not establish either Erdős 77 parent obligation. The finite graph argument below is written mathematics; the two Lean candidates isolate scalar cancellation and square control, not the full theorem.

## 1. Finite averaged variance theorem

Use the notation of BoundaryTraceCollisions.md: n>=4, 1<=k<=n-2, every same-color edge codegree at most T, s=4T+5-n>=0, signed adjacency a, signed degree q_w, Q=sum q_w²<=n(n-1)s/3. Put D=n-2, e=k²s/n, and assume e<=1/16. Choose the good rows G by |q_w|<=D/(4k), with g=|G| and b=n-g. Then

    b/n <= (64/3)e,
    E[V(S)]/n² <= (2^k-1)/n + 30e.                    (A)

Here V(S) is the good-row histogram variance of the exact all-anchor collision identity (3) in BoundaryTraceCollisions.md. All averages use uniform k-element subsets without replacement.

Proof. For distinct w,z in G, put u_wz=(s-a(w,z)(q_w+q_z))/D. The exact agreement formula gives 2H/D<=1+u_wz, dropping the nonpositive -1-4delta. Since k*s/D<=2e<=1/8 and 2k*|q_w|/D<=1/2 when both row magnitudes are summed, |k*u_wz|<=5/8. In particular 1+u_wz>0. The elementary Taylor bound exp(x)<=1+x+x² for |x|<=1 follows from the exponential series (sum_{j>=2}1/j!<1); hence

    2^k choose(H,k)/choose(D,k) <= (1+u_wz)^k
                                  <= 1+k*u_wz+k²*u_wz².

The first-order term must be averaged, not maximized. Let q_w^G=sum_{z in G}a(w,z) and q_w^B=q_w-q_w^G. Symmetry and the zero diagonal imply the exact cancellation

    D sum_{w!=z in G} u_wz
      = g(g-1)s -2 sum_{w in G} q_w q_w^G
      = g(g-1)s -2 sum_{w in G}q_w² +2 sum_{w in G}q_w q_w^B
      <= n(n-1)s +2b sqrt(nQ),                       (B)

using |q_w^B|<=b and Cauchy-Schwarz. The quadratic term satisfies

    D² sum_{w!=z in G}u_wz²
      <= 2n(n-1)s²+8(n-1)Q,                          (C)

by (s-a(q_w+q_z))²<=2s²+4q_w²+4q_z², valid for a=±1. The good row count follows by Markov, b<=16k² Q/D², and D>=n/2.

Insert the pair upper bound in the exact collision identity. The off-diagonal coefficient choose(D,k)/choose(n,k) is in [0,1]; (B),(C) give nonnegative upper bounds. The diagonal contribution is at most (2^k-1)n. Consequently, after division by n²,

    E[V]/n² <= (2^k-1)/n + 2e + 4(b/n)sqrt(e/3)
                           + 8e² + (32/3)e
               <= (2^k-1)/n + 30e.

The last inequality uses b/n<=(64/3)e, e<=1/16, and 256/(3 sqrt(3))<50. This proves (A). It also yields average total-variation stability under the earlier assumptions without the cube-root loss in the good-row collision bound.

## 2. Improved off-diagonal transfer

Suppose the graph is a genuine red-K_r / blue-K_r avoider with 2<=t<r, R(t,t)<=k, d=2^t and U=R(r-t,r)-1. The sharp projection inequality (3) of BoundaryTraceProjection.md gives

    max(0,g-k-d U)² <= (d-1) E[V].

By (A), along a sequence n->infinity, it now suffices that

    2^(k+t)/n -> 0,        2^t k² s/n -> 0,

rather than the previous stronger second assumption 2^(2t) k² s/n ->0. Indeed e->0, b=o(n), k=o(n), and d E[V]/n²->0. Therefore

    n <= (1+o(1)) 2^t (R(r-t,r)-1).

The improvement comes from symmetry cancellation of the signed linear term over the good rows. It does not assume random signs, near regularity beyond the degree-energy identity, or full shattering. The conference-bound slack hypothesis is still unproved for general Ramsey-critical sequences. No unconditional bound or new prize solution is claimed.

## 3. Evidence

check_averaged_agreement.js is a deterministic exact-integer replay on Paley graphs of 21 prime orders and their first one to three vertex deletions, subject to n>=4. For each eligible k<=12 it checks the pair polynomial majorant by clearing denominators, the actual signed cancellation, the square sum bound and the exact all-anchor collision variance against (A). Two identical executions are recorded in averaged_agreement_test.json. This is a finite consistency check, not proof by testing. AverageAgreement.lean contains only the two scalar helpers; native verification is pending. Existing primary W16/W840 paths and publisher intake are untouched.
