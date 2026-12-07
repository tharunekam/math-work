# Weighted cancellation and prescribed prime scales in close Euler landings

Paper results for the w28 Erdős 50 investigation, following close-landing blobs 801079ec0ead7050bcc019bab60976647564732b and b400a35b93952c6650125d9b1012f04945031828. The three estimates are unconditional. The scale-occupancy assumption in part III is essential to that argument. Part I makes no occupancy assumption.

Fix 0<x<1 real, write r_n=φ(n)/n, d_n=φ(n)−xn>0, A_n=φ(n)/d_n, and W_n=1/[d_n log²(2A_n)]. At a rational x=a/b these W are b times the raw-defect weights. Restrict to true immediately consecutive eligible close edges n→nq: with p=P⁺(n), assume p<A=A_n<q, 0<u=q−A<√A, and q<A_(nq). Subfamilies such as the 5 modulo 6 subtree at 3/4 are included. In a dyadic terminal-prime block Q≤q<2Q one has A≍Q at large Q. Put h=min(1,u), R=ω(n), G=gcd(n,φ(n)), S=ω(G), and L_Q=log log(3Q).

The identities d_n=xn/(A−1), d_(nq)=u d_n and A_(nq)=A(q−1)/u give

    W_(nq) ≪_x Q/[n u log² Q].                                        (1)

For a fixed n there is at most one q in 0<u<1. In 1≤u≤2Q integer spacing gives a total inverse-offset weight O(log Q). These estimates allow n to carry any number of potential close children.

## I. Large cancellation relative to the landing offset, without prescribed prime marks

Fix constants a>0, 0≤b≤a and ε>0 (these letters are rank parameters in this part). The sum of W_(nq) is finite over all edges satisfying, at sufficiently large Q,

    R≤a log Q/log log Q,     S≤b log Q/log log Q,
    G min(1,u)≥Q^(1+b+ε).                                              (2)

In particular R=o(log Q/log log Q) allows a fixed exponent 1+ε in the last condition eventually, by reducing the slack slightly. More generally sparse cancelled factors S=o(log Q/log log Q) suffice for that same conclusion when R=O(log Q/log log Q). Condition (2) need not give a fixed power lower bound for u when G grows faster than every power of Q. It counts even those eligible edges; it is not an existence claim in a prescribed parameter range.

**Arithmetic moment estimate.** For fixed integers r≥1, 0≤s≤r and Q≥3,

    ∑_{P⁺(n)<2Q, ω(n)=r, ω(gcd(n,φ(n)))=s, r_n>x} G/n
       ≤ binom(r,s) r^s (C_x L_Q)^r,                                  (3)

summing squarefree n. List the primes p₁<…<p_r. For each cancelled p_i choose a later witness p_j with p_i|(p_j−1), which exists by the squarefree totient product. Bound by summing all assignments of s distinct initial indices to a larger index apiece. There are at most binom(r,s)r^s assignments, including an overcount if a prime has multiple witnesses. For a fixed assignment define D_j as the product of all primes pointing to p_j, using 1 for an empty product. The fixed assignment supplies the congruences p_j≡1 mod D_j. For true n with that exact set of cancelled primes, G=∏D_j. In the resulting upper sum we use precisely ∏D_j in the numerator even when we allow extra cancellations; we do not replace it by the larger actual common divisor in that relaxed sum.

At step j, D_j depends only on the preceding primes. If the prefix has any feasible completion, D_j≤2Q and φ(D_j)/D_j≥r_n>x, since D_j|n. A fixed D with those properties satisfies

    ∑_{p≤2Q prime, p≡1 mod D} D/p ≪_x L_Q.                            (4)

For D=1 this is the usual prime reciprocal bound. For D≥2 the possible p=D+1 contributes ≤1. Above 2D, the Brun–Titchmarsh bound π(t;D,1)≤2t/[φ(D)log(t/D)] and partial summation give O((D/φ(D))(1+log log(3Q))). This proves (4). For each feasible prefix, summing its next factor D_j/p_j costs at most C_xL_Q; infeasible prefixes can be dropped. Iterating the uniform bound (or working backward from j=r) controls the total product by (C_xL_Q)^r. This proves (3).

Over the ranks in (2), log of the right side of (3) is at most (b+o(1)) log Q: the term s log r gives this leading contribution; r log(C_x L_Q) and log binom(r,s) are o(log Q). The number of possible (r,s) is Q^o(1). For a fixed n satisfying the lower bound in (2), its possible 0<u<1 child costs at most G/Q^(1+b+ε) in inverse-offset weight. The u≥1 children can occur in the retained set only if G≥Q^(1+b+ε), so their total costs at most O(G log Q/Q^(1+b+ε)). Multiply (1) and sum using (3). This gives O(Q^(−ε/2)) per sufficiently large dyadic block, a convergent series. A bounded block has only finitely many parents. There is no historical-defect budget in (2). This sector does not include fixed raw landing defect 1: then G=1, since the parent's G divides its child's raw defect at a rational.

## II. An offset adaptive to arbitrary rank, including offsets smaller than every fixed power

Let B_Q=∑_{p<2Q}1/p. Fix 0<ε<1. The close landings satisfying

    r=R≥4e B_Q,       Q/h ≤ (r/(e B_Q))^((1−ε)r)                      (5)

have a finite total weight. There is no upper bound on r. This keeps the factorial rather than fixing an exponent B in u≥q^(−B).

Put U_r=(r/(e B_Q))^r. For a given parent, the u<1 inverse offset from (5) is at most U_r^(1−ε)/Q. For the u≥1 family, Q≤U_r^(1−ε) is necessary, and the reciprocal offsets sum to O((log Q) U_r^(1−ε)/Q). Dropping all other parent restrictions, the total 1/n at rank r is ≤B_Q^r/r!≤U_r^(−1). Therefore (1) bounds the block by O_x((log Q)^−1 ∑ U_r^(−ε)) over the relevant ranks. In this range U_r≥Q^(1/(1−ε)), and U_r≥4^r. Split U_r^(−ε) into equal factors: their sum is ≤Q^(−ε/[2(1−ε)])∑4^(−εr/2). This is summable over dyadic Q. Along any sequence with r log(r/(eB_Q))/log Q→∞, the permissible offsets extend to scales smaller than every fixed power of Q. The result still leaves the portion where the logarithm of 1/u is too large in comparison with r log(r/(eB_Q)).

## III. A convergent class at any rank under explicit prime-scale occupancy

Fix 1<λ<2. Choose a fixed sufficiently large T_*>1, depending only on λ and x. For every large dyadic Q set s=floor(log_λ(log Q/log T_*)), T_i=Q^(λ^(i−1−s)) for 1≤i≤s+1. Then T_*≤T₁<T_*^λ, T_(s+1)=Q and T_(i+1)=T_i^λ; choose T_* so that successive intervals [T_i,2T_i) are disjoint. Require that the parent n contains at least one prime factor in every [T_i,2T_i), 1≤i≤s. For each fixed

    0<c<1/(2 log λ),

all such edges with u≥exp[−c(log log q)^2] have finite total W. This works for low or high rank and even G=1. It does not say that any unmarked range is occupied, nor that paths with missing scales have negligible weight.

To see this, choose one mark p_i from each interval and remove these s primes from n to form v. Counting every possible choice is an upper bound. The close-parent identities force x<r_n≤x+C_x/Q. Put v_i=v∏_{j≤i}p_j. At any feasible insertion step,

    x<r_(v_i)≤x+C_x'/T_(i+1).

Deleting all larger marked factors from n increases the ratio by at most ∑_{j>i}1/p_j≤C/T_(i+1), since the scales grow at least geometrically, and at i=s the original bound applies. For fixed v_(i−1), the function of a prospective p_i is r_(v_(i−1))(1−1/p_i), with derivative ≥x/(4T_i²) on its box at a feasible prefix. Thus p_i is confined to one interval of length O_x(T_i²/T_(i+1)). By the short-interval Brun–Titchmarsh upper bound, the reciprocal-weight sum over these candidate primes is

    ≪_{x,λ} T_i/[T_(i+1)log T_i].

Indeed T_i²/T_(i+1)=T_i^(2−λ) grows as a positive power; a smaller candidate interval can be enlarged to the stated length before using this bound. Constants are independent of i and s. Extend the running bound to all feasible prefixes and multiply over the insertions. Summing 1/v over all squarefree prime factors <2Q costs at most ∏_{p<2Q}(1+1/p)≪log Q. Therefore the total 1/n of marked parents in this local ratio band is bounded by

    (log Q) (C_(x,λ))^s (T₁/Q) / ∏_{i=1}^s log T_i
    ≤ Q^(−1) exp[−(log log Q)^2/(2 log λ)+O_(x,λ,T_*)(log log Q)].

Here log log T_i=log log T₁+(i−1)log λ and s=(log log Q)/(log λ)+O(1). Applying (1), the reciprocal cost of the at most one sub-unit offset is exp[c(log log Q)^2+o(1)] on this dyadic block; all larger offsets cost O(log Q). The resulting upper bound is exp[−c'(log log Q)^2] with a fixed c'>0 at all sufficiently large Q. It is summable over Q=2^j, since log log Q=log j+O(1).

The same deletion argument gives a simpler finite-scale tradeoff. Suppose fixed disjoint exponent bands [a_i,b_i], 0<a₁≤b₁<a₂≤b₂<…<a_s≤b_s<1, are each occupied, with a mark p_i between Q^(a_i) and Q^(b_i). Set a_(s+1)=1. Summing complete dyadic cells within the bands costs only Q^o(1) because s is fixed (end cells may be enlarged). The integer-spacing bound at insertion is O(1/T_i+T_i/T_(i+1)), giving a factor Q^(−E+o(1)) with

    E=∑_{i=1}^s min(a_i,a_(i+1)−b_i).

The residual reciprocal weight at rank at least r−s contributes its usual factorial tail. Hence for fixed B≥0, α> B+1−E, the sum with u≥q^(−B) and R≥α log Q/log log Q is finite. Indeed the tail is ≤Q^(−α+o(1)), and (1) with integer spacing costs O_B(Q^(B+1)log Q) per parent in this coarse estimate. When B=0 the retained offsets have u≥1 and the same argument works. The stated bound is only for disjoint specified bands and the guaranteed exponent E, which allows their extreme endpoints.

Primary tool for the prime estimates: H. L. Montgomery and R. C. Vaughan, The large sieve, Mathematika 20 (1973), 119–134, interval Brun–Titchmarsh theorem, https://doi.org/10.1112/S0025579300004708 . The ordinary reciprocal prime and product bounds used here are Mertens' estimates.

**Remaining gap.** Neither the marked-scale theorem nor the factorial tail supplies required marks in all low-rank arithmetic patterns. A defect-one landing at 3/4 has G=1 and u=1/k_parent and may have neither the occupied prime scales nor an adequate relation between k_parent and the rank. An unconditional convergent dyadic bound for those remaining true solutions of 4φ(m)−3m=1, and the corresponding argument for other landing defects, are still missing. None of the estimates contradicts the strict fibre limit.
