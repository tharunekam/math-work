# A quantitative obstruction to a height-three dyadic ray before 2A

Paper argument and exact finite computations for MO 489584, 3 December 2026. This is a local theorem. The finite checkers are standalone programs, not Lean certificates for the registered root.

**Verification status.** All 12 exhaustive gates have now returned infeasible, including s=18, W=160 at 56,655,890 search nodes on the earlier build. The frozen readable source has independently completed s=7 through 17. This generic half-B corridor assertion awaits the separate stage-18 replay of that final source. All 28 integer dual certificates for s=19 through 46 have passed. The separately verified five first-departure families at s=7 use a different tail estimate and do not need the s=18 gate.

## Statement subject to the pending gate

Let S be an infinite set of positive integers for which every positive total has a unique shortest multiset, with shortest length f. Suppose B=2^k, all powers of two through B belong to S, and the first different coin above B is A with B<A<2B. Thus all coins strictly below A are exactly the powers through B. Assume that gaps immediately after coins of S are unbounded. We use the resulting facts that each positive denomination difference occurs at most twice and that no arithmetic progression of positive step is everywhere of rank at most two. Their short derivations follow.

Let Q be dyadic, s=log₂(B/Q)≥7, and B≤N≤2A−B/2. Then it is impossible that

    f(N+tQ) ≤ 3 for every nonnegative integer t.

The same proof applies whenever the room before 2A is strictly greater than the corresponding cumulative travel bound computed below. The arithmetic progression may have any phase modulo Q.

For the difference bound, two distinct two-coin multisets of the same sum force that sum to be a coin, by uniqueness of shortest representations. Suppose a<b<c are three lower endpoints of pairs at the same positive difference d. Then a+b+d and a+c+d are coins via (a+d)+b=a+(b+d) and its c analogue. From (a+c+d)+b=(a+b+d)+c and (a+c+d)+(b+d)=(a+b+d)+(c+d), both a+b+c+d and a+b+c+2d are coins. The compared multisets in the first equality differ since a+c+d>c, and in the second since a+c+d>c+d. Thus a+b+c+d is another lower endpoint at difference d. Repeating with a,b fixed gives an infinite arithmetic progression c+j(a+b+d) of coins, contradicting the unbounded gaps. This proves the bound of two.

The order-two obstruction also follows directly from the difference bound. Write M(X)=|S∩[1,X]|. Counting all positive differences gives M(X)≤3√X for X≥1. If a fixed arithmetic progression had eventual rank at most two, it would supply ≫X different sums of at most two coins up to X, with the implicit constant depending on its step. Hence M(X)≥c√X eventually for some c>0. Choose an integer R with 3/√R≤c/2. Each sufficiently late block (X/R,X] contains at least c√X/2 coins. For a large positive integer L and L≤X≤c²L²/64, split the block into at most 2X/L bins of diameter at most L. Their mean occupancy is at least two; Cauchy–Schwarz gives at least c²L/32 intrabin pairs. The disjoint blocks obtained from X=R^j L in the given range number arbitrarily many as L increases. Their combined pairs eventually exceed 2L, violating the bound of two pairs for each difference from 1 through L. This proves the obstruction even for an eventual order-two bound on a fixed progression.

## Why a failed local covering produces a finer ray

First recall the single-step lemma in ../resume-departure/RANK_STEP.md. If x≥2^q p, f(x)=q, R(x) omits p, the dyadic chain p,2p,…,2^q p is available, and f(x+p)≤q, then the entire progression from x+p with step p has rank at most q. To see this, put N₀=x+p and let t>0 be the first failing index. Appending p at the preceding point gives rank exactly q+1 at N₀+tp. For each i≤q with 2^i≤t, append 2^i p to an optimum at index t−2^i. This new representation has at most q+1 terms and hence, by uniqueness, forces 2^i p into the failing optimum. If t≥2^q the q+1 forced powers sum to (2^{q+1}−1)p<N₀+tp, a contradiction. Otherwise put j=bitlength(t) and z=2^j−1−t<2^{j−1}. Removing the j forced powers leaves an optimum of length q+1−j at N₀−zp. For z≥1, the number z−1 has at most j−2 bits; appending them, scaled by p, yields x in at most q−1 terms. For z=0, the multiset R(x) together with 2^j p also represents N₀+tp in q+1 terms, but omits the forced p. Each case is impossible.

In particular, for every actual center C≥B, the multiset consisting of C and any at most two distinct powers strictly below B is uniquely shortest. For a set E of q=1 or 2 such powers, induct on q. Put p=min E and x=C+sum(E without p). By induction f(x)=q and R(x) omits p. We have 2^q p≤B≤x by the number of distinct powers in E. A failed augmentation would force a full rank-at-most-q progression, contradicting the assumed order-two obstruction. The empty mask is immediate.

Call p a fractional digit at a ray point n when p is a binary power in R(n) smaller than Q. In the window B≤n<2A there is at most one coin ≥A. If that coin is present, retain it as an anchor, along with every copy of B in R(n). If no such coin is present, the optimum uses only binary coins. Carrying proves it has at least one B, because a multiset of distinct powers below B sums to at most B−1. Retain all copies of B as the anchor in this case. The anchor U is nonempty and its total is at least B. Every other coin forms a set E of distinct binary powers <B, since equal smaller powers can be carried. Write b=|U|. If E has a fractional digit then 1≤b≤2 and b+|E|≤3.

Adjoin the 4−b−|E| least missing powers from Q,2Q,4Q,…, forming a nonempty F. Here sum F≤3Q. If b=1 and E consists of one fractional bit, F is {Q,2Q}; if b=1 and |E|=2, at most one of Q,2Q is already used and just one new bit is needed; and if b=2, E is one fractional bit and F={Q}. The four-term candidate M=U+E+F is not optimal at n+sum F, on the given ray. Delete least digits of E∪F while retaining U until an optimal predecessor is first reached (U itself is optimal by being a submultiset of R(n)). Let p be the final deleted digit and q the predecessor's size. Its total x≥B, it omits p, and f(x+p)≤q because the pre-deletion candidate was nonoptimal. To use the single-step lemma, 2^q p≤B is needed. If no digit was deleted before p, q=3 and p<Q, so this follows. More generally a bit from F survives up to the last failed candidate, since all submultisets of R(n) are optimal. If p≥Q, all grid bits from Q through p/2 had already been deleted (F fills the least gaps), as had a fractional bit. Therefore if Δ=3−q bits were deleted before p, 2^q p≤4Q≤B. This also holds if p<Q. The condition x≥2^q p follows.

The resulting rank-at-most-q ray cannot have q≤2. Thus q=3, there were no earlier deletions, p is the smallest digit of E∪F and p≤Q/2. The finer ray starts exactly at N'=n+sum F. It satisfies

    n ≤ N' ≤ n+3Q,       Q'=p≤Q/2.

This proves the transfer also for a pure-binary fractional optimum and for an arbitrary original phase. The argument uses the old ray beyond 2A only as a rank bound, where no classification of its representations is required.

## Translation-independent finite covering problem

Take W consecutive ray sites, all in [B,2A). Suppose no fractional digit occurs at any of them. Select one actual coin C≥B from R(n); a nonbinary coin if there is one, or one B otherwise. The residual consists of at most two dyadic coins from Q through B, with repetition permitted. All chosen C have the same phase as N modulo Q. In coordinates relative to the first site of this window, every target t=0,…,W−1 has the form c+e, where c is an integer center coordinate and

    e ∈ E_s = sums of zero, one or two elements of {1,2,…,2^s} (powers of two, repetitions allowed).

Allow every possible coordinate c=t−e, including negative ones. The same actual center may serve several targets. This relaxation has no start or phase parameter. The allowed residuals include a pair B,B even when the chosen center was B.

The protected masks consist of sums u of at most two distinct powers normalized to 1,…,2^{s−1}. Write wt(u) for their size. Two distinct center coordinates cannot have difference ±(u−v) if v is a sum of at most wt(u) powers through 2^s, repetitions allowed. Indeed the protected candidate at one real center has cardinality 1+wt(u), and the other validated candidate at the matching total has at most that size. The two multisets differ because the larger of their distinct centers exceeds B, whereas every residual coin is at most B. The known uniqueness and optimality give the contradiction. Call the resulting set of prohibited positive differences D_s^+. A weaker prohibited set D_s used for the bin certificates consists of positive differences between two protected masks with arbitrary sizes ≤2. Both masks in that weaker set are independently optimal, so equal sizes need not be assumed.

A complete cover without fractional digits must therefore provide a choice e_t∈E_s for each tested t such that every nonzero |(t−e_t)−(u−e_u)| avoids D_s^+. The actual centers also have at most two pairs at each fixed positive difference. The finite position searches need only the prohibited differences; the latter multiplicity bound enters the numerical and analytical estimates.

## Exact small-dimension gates

The proof uses the widths in height3_search_rows.json. The search in height3_positions.cpp works directly on domains of residual labels. For every target offset d and residual labels a,b it stores the condition that d+a−b is zero or its absolute value is outside D_s^+. It branches exhaustively on the smallest remaining target domain. Choosing one center marks every target it represents as satisfied; this is valid because the position constraints depend only on the chosen center. All other domains are intersected with its compatibility sets. Arc pruning for a small domain intersects each other domain with the union of labels supported by at least one of its alternatives. This removes only choices that were impossible before branching. A branch with an empty previously unresolved domain is impossible and a branch with every target satisfied is feasible. No domain is discarded because of objective value, probability or a timeout. The executable reports a separate nonzero exit on hitting a node cap. For the table, enable stronger differences, set the arc threshold to three, and require the completed node count in the certificate. The weaker Python depth-first search in height3_universal.py provides an independent lower-dimension cross-check using only D_s. Its values are evidence about this finite relaxation, not about a finite approximation converging with the index of S.

## Integer dual witnesses for stages 19 through 46

For each possible center c let w(c)=#{e∈E_s: 0≤c+e<W}. Full coverage requires the sum of w(c) across chosen centers to be at least W, even if some shifted masks overlap. Partition the integer line into blocks of d consecutive sites with a prescribed offset, and put b_i=max w(c) in block i. Only finitely many b_i are positive. Write k_i for the number of chosen centers in those blocks. Every intrablock center pair has a positive difference <d outside D_s. Across all blocks each such difference occurs at most twice. Thus

    sum_i binom(k_i,2) ≤ K = 2·#{1≤a<d: a is outside D_s}.

For any positive integer price p and denominator m, multiply the coverage inequality by m, charge p for each intrablock pair, and take independent maxima over k≥0. This gives the integer certificate

    coverage ≤ floor[(pK + sum_i max_{k≥0}(m b_i k − p binom(k,2)))/m].

The maximizing k may be taken to be ceil(m b_i/p) by successive differences. The file height3_dual_rows.json records s, W, d, block offset, p, m and the computed upper bound. Independent replay in verify_height3.py reconstructs both masks and coordinate weights from the definitions, using a sweep over the two endpoints −e and W−e for each residual. Every one of the 28 integer upper bounds is strictly less than W. Their summed travel is exactly 2018209378835/17592186044416 times B.

## A quadratic bound for the remaining dimensions

For s≥47 let P be the least power of two at least 4096s²; then P<8192s². Put w=log₂ P. On the test window t=0,…,P−1 partition center coordinates into intervals [−zP,(1−z)P) with integer z≥0. For a fixed center in block z, the nonnegative residual e=t−c has high quotient z or z−1 upon division by P, and its low part runs bijectively over all residues mod P. All actual e∈E_s have ordinary binary weight ≤2 using only the lowest s+2 digit positions; replacing repeated 2^s by 2^{s+1} is allowed for this upper bound.

For 0≤u<2^{s+2−w} define b_u=V(w,2−wt(u)), where V(w,j) counts w-bit masks of weight at most j and equals zero for j<0. Else put b_u=0. Here w<s+2 for s≥47. A center in block z covers at most g_z=max(b_z,b_{z−1}) sites since the two permitted families of low masks are nested. Thus sum g_z≤2 V(s+2,2)≤2s². Furthermore

    sum g_z² ≤ 2 [ V(w,2)² + (s+2)(w+1)² + binom(s+2,2) ].

Because P<8192s², w+1≤14+2 log₂(s)≤4√s for s≥47: the inequality holds at 47, and the derivative on the right exceeds that on the left throughout this range. We have V(w,2)≤(w+1)²≤16s. The bracket is therefore at most (256+32+1)s²=289s².

If there are k_z centers per active block, their intrablock pairs give sum k_z(k_z−1)≤4(P−1). The inequality k≤1+sqrt(k(k−1)) and Cauchy–Schwarz now bound the number of covered sites by

    sum g_z + sqrt[sum k_z(k_z−1) · sum g_z²]
      ≤ 2s² + 34 sqrt(2P) s < P.

The strict inequality follows from sqrt(P)≥64s, since 2/4096+34 sqrt(2)/64<1. Thus P test sites cannot all be covered. For all s≥47 their total travel is bounded by

    B · sum_{s≥47} (8192s²+2)/2^s = B · 9445377/35184372088832.

## End of the descent

At each stage s an impossible window of W_s sites advances at most (W_s−1)Q to the first fractional witness, then at most 3Q to the start of a new ray. Thus the total advance is at most (W_s+2)B/2^s and s strictly increases. Decreasing the step by more than a factor of two skips some of the nonnegative travel allowances. Starts never decrease, so all tests are at least B. Once the finite search table is fully replayed, its s=7,…,18 contribution for widths 16,21,25,32,33,34,96,100,112,128,144,160 is 48191/131072 times B. Including all subsequent dimensions gives the upper bound

    (16972601263143/35184372088832) B < 0.483 B < B/2.

Starting at stage j≥7 omits the earlier charges. For j=8,9,10,11,12,13 respectively, the upper bounds from the same table are 12024798938151, 8863703008295, 7008277136423, 5840046031911, 5238750610471, and 4929512965159, all in units B/35184372088832. Thus a protected three-bit mask E at a coin C can be justified locally whenever p=min(E) has log₂(B/p)=j≥7 and C+sum(E) has room for this remaining budget. The two-bit predecessor is always optimal; failure at the third bit would produce precisely the excluded ray starting at C+sum(E).

Therefore every test stays strictly below 2A even at the last stage. The strict descent of the dyadic step among positive integers cannot continue indefinitely; at Q=1 no fractional digit exists, contradicting the impossibility of covering that stage's test window.

This excludes the specified height-three ray. It does not show that a first nonbinary departure in general must produce such a ray at the required start and normalized dimension. Higher heights and any missing small-dimension startup cases require separate arguments.
