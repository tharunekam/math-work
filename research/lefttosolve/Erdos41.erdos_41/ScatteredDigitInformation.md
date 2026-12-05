# Scattered digit collision bounds and cross-scale information

Written necessary condition for the exact open root, not a kernel theorem. Unlike MiddleDigitProjection.md (single contiguous block, support bound), this gives collision entropy for arbitrary collections of digit blocks and an asymmetric inequality between disjoint subsets. Combining with a genuinely old anchor prefix gives a stronger information constraint for a positive-lower-density sequence. No finite frontier is searched.

## Exact integer packing for a scattered projection

Fix base b>=2, M=b^d, and let J be a nonempty subset of the d digit positions, expressed as s maximal contiguous blocks [l_i,l_i+k_i). Write q_i=b^(l_i), r_i=b^(k_i), r=product r_i, and

    pi(x)=(floor(x/q_i) mod r_i)_i.

Use Euclidean floor even for negative x. On any interval of length M in the integers each projected vector has exactly M/r preimages. For a finite ordinary integer B3 set P in [0,M), put m=|P|>0, n_t=|{x in P:pi(x)=t}|, u=max n_t, and T=sum_t n_t(n_t-1). Set C=3^(s+1) M/r. The following hold:

    n_t [T-n_t(n_t-1)/2] <= C,       u T <= 2 C,
    T^2 <= 2 C m,                   u <= 1+(2 C)^(1/3).        (1)

For disjoint subsets U,V of the same B3 set P, writing u_U for the maximum projected occupancy of U and T_V for the corresponding ordered unequal collision count of V, we have

    u_U T_V <= C.                                                (2)

In particular these estimates count exact integer collisions, not merely congruences of triple sums.

Proof. When pi(x)=pi(y), for each block independently write x=q_i h_x+v_x with 0<=v_x<q_i and h_x congruent to the i-th projected digit block; similarly for a,y. The Euclidean quotient of v_a+v_x-v_y by q_i belongs to {-1,0,1}, so pi(a+x-y) is pi(a) plus a vector in {-1,0,1}^s, componentwise modulo r_i. This is an inclusion: carries at different blocks need not be independent. Every reduced signed triple (negative member distinct from both positive members; positive pair unordered, including repetitions) gives a different integer: compare two sums and use B3 to identify the resulting positive triple multisets, then cancel the negative members. The values are in [-M,2M), with at most C integers available for each fixed pi(a)=t and its carry variants.

For a fixed t, count all a,x,y with pi(a)=t, pi(x)=pi(y), and y distinct from both positives. If pi(x)=t order the positive pair; otherwise a is already designated uniquely. This yields n_t binom(n_t,2) + n_t sum_{w!=t} n_w(n_w-1) labels, the left side of (1). They are all different signed labels. Thus uT<=2C. Since T<=m(u-1)<=mu, T^2<=2Cm. Also u^2(u-1)<=uT<=2C, so (u-1)^3<=2C. For (2) take a in U with fixed projection, x,y in V with equal projection and x!=y. All are reduced and the positive member a is distinguished by disjointness. The count is exactly u_U T_V. This proves (1)-(2).

## Collision entropy for arbitrary partitions

Let X be uniform on P and let p_J be the law of pi(X). From (1),

    sum_t p_J(t)^2 = 1/m+T/m^2 <= 1/m+sqrt(2*3^(s+1) M/(r m^3)).
    max_t p_J(t) <= 1/m+(2*3^(s+1) M/r)^(1/3)/m.               (3)

Thus at critical size m>=c M^(1/3), with Shannon entropy H and collision entropy H2 (natural logarithms), every J satisfies

    H(pi(X)) >= H2(pi(X)) >= min(log m, (log r)/2) - O_c(s+1).

For a partition into k digit selections J_i, with total number of maximal contiguous blocks S, summing the estimate and subtracting H(X)=log m gives

    sum_i H(pi_i(X))-H(X)
      >= sum_i min(log m, (log r_i)/2) - log m - O_c(S+k).       (4)

Here the r_i in (4) denote cardinalities of the whole selection's alphabets. The entropy difference is relative entropy to the product of the marginal distributions. For instance, partition into any bounded number of contiguous selections, each with lengths <=2d/3; up to O_c(k) rounding terms this difference is at least (log M)/6-O_c(k). Equation (4) also covers scattered selections with total boundary count o(d). In particular many large digit observations necessarily share extensive information even though every fixed-arity set of individual positions may have almost uniform joint statistics (JointDigitUniformity.md).

## Stronger bound from an old prefix, not just critical-size finite sets

Suppose A has positive lower cubic density, with |A intersect [0,H)|>=c H^(1/3) at all sufficiently large H. Set P=A intersect [0,M), M=b^d. For J entirely above digit position h-1, put H0=b^h. Every element in A intersect [0,H0) has projection zero. The first inequality in (1), with t=0 and n_0>=c H0^(1/3), now bounds

    T <= 2*3^(s+1) M/(r c H0^(1/3)).                           (5)

This uses the same old elements in the full prefix, not a disjointness assumption or a modular collision hypothesis. For the full high suffix J=[h,d), one has s=1, r=M/H0, giving T<=18 c^(-1) H0^(2/3). The collision probability of that suffix is at most

    1/m+18 c^(-1) H0^(2/3)/m^2.

Choose h=floor(d/2), H0=b^h, and let L=X mod H0, Z=floor(X/H0). Since H0^(2/3)<=M^(1/3)<=m/c, the high suffix collision probability is at most (1+18/c^2)/m. Thus H(Z)>=log m-O_c(1) and H(X|Z)=O_c(1), uniformly in d. By (3) on the low prefix, H(L)>=(log H0)/2-O_c(1), since log m>= (log M)/3+log c. Consequently

    I(L;Z) = H(L)+H(Z)-log m >= (log M)/4-O_(b,c)(1).            (6)

This improves the general finite critical-set lower bound (log M)/6 for the balanced cut; it uses critical growth at both M and sqrt(M). In particular the loss of low digits under the upper-half projection is only bounded conditional entropy, while the low-half digit law itself carries at least a quarter of the full word's information. This quantifies a long-distance dependence involving an unbounded number of digits.

There is also a strong support obstruction to independently resampling the halves. Let p_L,p_Z be the respective marginals and let U be their product law on all M words. As each edge (l,z) in P is unique, (3) gives

    U(P)=sum_(l,z in P) p_L(l)p_Z(z)
        <= (max_l p_L(l)) m sum_z p_Z(z)^2
        <= O_(b,c)(M^(-1/6)).

Thus the total variation distance of the product law from the true uniform prefix law tends to one at this explicit rate. More generally, for a mixture of R product laws within total variation epsilon of the uniform prefix, conditional independence given the mixture component gives mutual information at most log R. The finite entropy continuity bound |H(p)-H(q)|<=epsilon log alphabet_size+h_2(epsilon) for epsilon<=1/2, applied to both marginals and their joint law, gives

    log R >= (1/4-2 epsilon) log M - O_(b,c)(1)-3 h_2(epsilon).

For any fixed epsilon<1/8, a bounded mixture of product laws across the middle cut is therefore impossible. This also gives a quantitative necessary state-space lower bound for a model where both halves become independent given a finite interface state. No claim is made that a general B3 set has such a representation.

## Audit and remaining obligation

An independent integer-only test enumerated 277 B3 sets (including the 15-point attaining row and independently generated random greedy sets), 39,824 digit projections in bases 2 through 5, including 29,361 noncontiguous projections, 39,660 disjoint-block checks of (2), and 1,341,363 signed labels. It checked the carry inclusion, the exact label count for every fixed projection, uniqueness, and both capacity inequalities. All passed. These finite tests are not a Lean proof.

The latest inspected branch tip before this work was 651e6ffff402759919acbef22e06987db0af63d9; the compare from the previous joint-digit commit showed extensive concurrent work (including weighted Fourier restriction, pair-sum rectangles, rank-16 search and kernel receipts). No duplicate finite shard was started. The four original depth-15 receipts and opening checkpoint independently reconcile to 33,608,892+1,420,726,015+1,520,066,998+952,479,364+1,508,493,540=5,435,374,809 visits, covering all 38,690 seeds; all five jobs in 47496292885 returned success. The witness job 47510630714 and collision projection production job 47520032756 also returned success. The generic saturated-root transfer receipt explicitly excludes a production replay of the upstream-importing modules, so it is not an exact root proof. The fixed-prefix nineteen-point native result is still distinguished from the corresponding full numerical kernel certificate.

The official desk page still shows the exact root open; its active count was zero in the more recent page, while the older generated agent brief still had one agent. The brief's continuum and mixed-window notes were read; the branch's marked recurrence and sparse prefix transplantation were also consulted. Equations (1)-(6) are exact-arithmetic necessary constraints, with the old-prefix enhancement new relative to the inspected digit projection and digit bias notes. They neither establish that any critical sequence has a bounded-information interface nor contradict the possibility of an unrestricted sequence with extensive dependence. The missing root contradiction remains; no full proof/disproof, independent checker verdict, or publication is claimed.
