# Central pair exclusion masks and a stronger low-totient upper bound

2026-12-08. Written elementary proof plus exact native Python finite audit, not Lean or official acceptance. No claim of historical novelty. The growing-length modular expansion and prize root remain open.

Let K(M) be the least positive common length guaranteeing distinct representatives for any independently placed progressions of distinct nonzero directions in Z/MZ. Put u=phi(M), D=tau(M), and

    c(M) = min_{t|M,t>1} (M/t) max_{j in U(t)} min(j,t-j),
    L0 = M u/(M+2u).

Here U(t) is the unit group. We prove, for any fixed epsilon>0 and sufficiently large M,

    K(M) <= M - floor(min(c(M), L0-C_epsilon M^epsilon)).       (1)

This improves the preceding M-1-phi(M)/3 sufficient length on low-totient moduli. In particular, as phi(M)/M -> 0,

    K(M) <= M-(1-o(1)) phi(M).

For odd low-totient M the minimum in (1) is the second term, since c(M)>=(M/3) and L0<M/4. Consequently the sufficient complement is asymptotically at least phi(M)/2 rather than phi(M)/3. This is a near-saturation estimate, not a polynomial saving for the original prize.

Separately, using exact pair exclusion masks, we establish the sharp formula K(M)=(M+M/p)/2 for **every odd 3<=M<=3003**, where p is the least prime factor, including all 29 low-totient exceptions to the preceding analytic theorem. For example K(105)=70, K(1155)=770 and K(3003)=2002. The low-totient finite proof is computational and uses only pairwise exclusions, not the proper-order exclusion term.

## 1. Exact pair exclusion masks

Let ell=M-k, 1<=ell<=c(M), and let B be the missing sites in a support A. As k>=M/2, all proper-order rows are saturated. If no unit direction has an eligible row, Hall follows by the saturated-coset theorem in CyclicOrderCompression.md. If a unit direction is eligible, apply a unit dilation and translation so B is a subset of [0,ell-1]; for h=|B|>=2 also translate its minimum to zero. The cases h<=1 are automatic.

For a nonzero difference delta modulo M, of additive order t=M/gcd(M,delta), put g=M/t and write delta=g v with v a unit mod t. Define

    J_t(ell)={j in U(t): g min(j,t-j)>=ell},
    F_delta={d in U(M): min(delta/d mod M, -delta/d mod M)>=ell}.

Each d in F_delta is excluded: both holes would have to lie inside the complement of a k-term row, an ell-term block whose signed index distance is at most ell-1. Reduction U(M)->U(t) is onto by CRT, with constant fibres. Under this reduction F_delta is the preimage of v J_t(ell)^(-1). In particular

    |F_delta| = u |J_t(ell)|/phi(t).                            (2)

The union F(B)=union_{delta in B-B,delta!=0} F_delta is a subset of the truly excluded full-order directions. Hence the single sufficient inequality

    |F(B)| >= h-1                                             (3)

implies Hall even if every proper-order direction is eligible: the total eligible nonzero directions is at most M-1-|F(B)|<=M-h. No independence between these exclusion masks is assumed.

## 2. A central unit interval estimate with an explicit error

Set a=ceil(ell*t/M)-1. Since ell<=M/2, the noncentral units are precisely those in the two disjoint end intervals of a integers. Mobius inversion gives

    #{1<=j<=a:gcd(j,t)=1} <= a phi(t)/t + tau(t).

Therefore, writing c_t=|J_t(ell)|,

    c_t >= phi(t)(1-2ell/M)-2 tau(t).                           (4)

Combining (2),(4), and phi(t)/t>=u/M for t|M,

    |F_delta| >= u(1-2ell/M)-2 M D/t.                           (5)

If B has h>=2 holes and fits in an ell-term block, its integer signed differences are distinct modulo M whenever distinct as integers; in particular B-B contains at least 2(h-1) nonzero residues. Let T be the largest additive order of any such difference. Since there are exactly phi(t) residues of order t,

    2(h-1) <= sum_{t|M,1<t<=T} phi(t) <= T D.

Selecting a difference of maximal order in (5) gives the new unconditional estimate

    |F(B)| >= u(1-2ell/M) - M D^2/(h-1).                        (6)

There is also a uniform constant c_*>0 with |F(B)|>=c_*u whenever ell<=min(c(M),M/3). To see this, for sufficiently large t use tau(t)/phi(t)->0 in (4) to get c_t>=phi(t)/6. For the finitely many smaller t, ell<=c(M) guarantees at least one central unit, so the minimum positive fraction is bounded below by an absolute constant. This uses only the standard elementary bounds tau(t)=t^{o(1)} and phi(t)=t^{1-o(1)}.

Put R=M D^2/(c_*u). For ell<=min(c(M),L0-R) we have ell<=M/3. If h-1<=c_*u, the constant-fraction estimate proves (3). Otherwise (6) yields

    |F(B)| >= u(1-2ell/M)-R >= ell >= h,

because u(1-2ell/M)-ell=(1+2u/M)(L0-ell)>=R. This proves the exact sufficient condition with R. Since R=M^{o(1)}, it proves (1). For bounded M or nonpositive floor use the elementary k=M-1 bound. The previous explicit central-unit calculation gives c(M)>=M/6, so for phi(M)/M->0 the minimum is asymptotically L0~phi(M), as claimed.

For an exact finite alternative to the divisor error, let T_h be the least divisor T with sum_{t|M,1<t<=T} phi(t)>=2(h-1). For each h in [2,ell], the sufficient check

    min_{t|M,t>=T_h} u c_t/phi(t) >= h-1

also follows directly from the maximal-order argument. It does not use asymptotic estimates.

## 3. Complete finite certification by monotone masks

For odd M, let p be the least prime factor and set ell=(M-M/p)/2, k=M-ell. The earlier DivisorStrataCyclicMatching.md proves the sharp lower bound at k-1 for every odd M and sufficiency for 2phi(M)>=M-1. It remains to check the low-totient exceptions.

For each such M<=3003 the accompanying checker constructs F_delta for every 1<=delta<ell in two independent ways: by modular inverses of each unit and by forward multiplication by every central index. The masks agree exactly. By the normalization above it suffices to verify (3) for subsets of [0,ell) containing zero.

The search maintains a prefix B of h holes, its mask F(B), and the first still available integer s. It checks |F(B)|>=h-1. All descendants contain B, so if |F(B)|>=h+ell-s-1 then every descendant satisfies (3) and the whole subtree is certified. Otherwise the current B is checked individually and each possible next hole b>=s is visited, incrementing the mask by the union of F_(b-a) over a in B. This partitions the remaining subset space disjointly: a pruned node covers exactly 2^(ell-s) subsets and a nonpruned node covers its own subset plus its children. The checker asserts the exact sum of covered subsets is 2^(ell-1), not a sampled count. The search uses no floating point or probabilistic pruning. It only needs at most five holes in each visited prefix for this finite range.

The native run covers 29 low-totient moduli, 27,723,449 visited nodes, 27,679,676 pruned subtrees, 14,892 pair masks. The independent forward masks agree. The 29 sharp lower controls at k-1 pass: holes 0,M/p fit every full-order complement and each proper order has at least three cosets, so some coset avoids both. The separate small-modulus audit checks exact pair fibres, central-stratum estimates, true excluded unit directions by the largest gap test, and maximal-order bounds.

Run python3 check_central_pair_exclusions.py 3003 and compare with central-pair-exclusions-receipt.json. This finite proof and the analytic estimate (1) do not establish K(M)=(M+M/p)/2 for all odd M. No full Lean proof or upstream filing is warranted for these results.
