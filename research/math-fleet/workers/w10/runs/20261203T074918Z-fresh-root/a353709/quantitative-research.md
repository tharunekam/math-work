# A353709: quantitative prefix results

Status on 2026-12-03: mathematical arguments reviewed independently within this run; **not yet Lean-checked**. The original bijectivity conjecture remains open in this packet. These results are not an official checker receipt, and no new submission is claimed.

Let a(0)=0, a(1)=1. Thereafter choose the least unused nonnegative integer having no binary 1-bit in common with either of the preceding two terms. Let P_N={a(0),...,a(N-1)} for N>=1, M_N=max P_N and W_N=max{popcount(x):x in P_N}.

## Credited starting facts

The merged root statement is pinned at upstream commit a863f1f4d19cd28d108a7c9d19934c556da2caff. Prior work by fundedkaizen and Air-crypto establishes injectivity, the admissible-candidate property, and submask heredity. Air-crypto's pending R2 is recorded in references/R2-pr.json and references/R2-pending.lean. We use these facts rather than claim them as new.

The heredity fact is elementary: if x is chosen and y is a proper binary submask of x, then y<x and y is disjoint from both preceding terms. If y had not been used, it would have been a smaller candidate. Thus every P_N contains every binary submask of each of its members.

## Every term satisfies a cubic bound

For all n>=0,

    27*a(n) <= (n+2)^3.

The cases n=0 and n=1 are immediate. Fix n>=2, write x=a(n)>0, A=a(n-1), B=a(n-2), and let P be the n earlier values. A and B are disjoint masks. Form three finite sets:

* F_A: all submasks of A;
* F_B: all submasks of B;
* F_C: all c<x disjoint from A and B.

Submask heredity puts F_A and F_B in P. Greedy minimality puts F_C in P. Their pairwise intersections are exactly {0}. Therefore, if their cardinalities are alpha,beta,gamma,

    alpha+beta+gamma-2 <= n.

Every integer m<x has the unique disjoint decomposition

    m = (m AND A) OR (m AND B) OR (m with A's and B's bits cleared).

Its three components lie in F_A,F_B,F_C: in particular the last component is <=m<x. This defines an injection from {0,...,x-1} into their Cartesian product. Hence x<=alpha*beta*gamma. The three-variable arithmetic-geometric mean inequality gives

    27*x <= 27*alpha*beta*gamma
          <= (alpha+beta+gamma)^3
          <= (n+2)^3.

This is a direct argument at an arbitrary term. It does not assume all record maxima are powers of two; that assumption is false, since a(11)=40 is a new maximum after 32. First crossings of powers of two are singletons, but ordinary records can have multiple bits.

## A quantitative three-mask cover of every prefix interval

Every m<=M_N is the disjoint union of at most three masks in P_N. To see this, apply the preceding decomposition at the occurrence of M_N. For the third component c, either c<M_N and greedy minimality puts it in the earlier prefix, or c=M_N and it is the current value. Small prefixes with maximum <=1 satisfy the statement directly using zero masks.

Air-crypto's prior R2 already gives a nonquantitative two-mask cover of every natural number by attained values. The observation here is that **all three components lie in the same prescribed finite prefix** whose maximum covers m.

## Maximal Hamming weight has logarithmic order

For every N>=1, set L=floor(log2 N). Then

    ceil(L/3) <= W_N <= L.

Upper bound: a W_N-bit value has 2^W_N distinct submasks, all in P_N by heredity. Therefore 2^W_N<=N.

Lower bound: N distinct nonnegative integers have maximum at least N-1. The mask m=2^L-1 is <=N-1<=M_N. Its prefix three-mask cover has disjoint components, each with at most W_N bits. Consequently L=popcount(m)<=3*W_N.

In particular the sequence has arbitrarily large Hamming weight. This does not establish that any prescribed finite set of bit positions is simultaneously present.

## Remaining obstacle

The root requires every finite binary mask to occur. Neither a cubic value bound, logarithmically growing maximal weight, nor a decomposition into attained masks establishes that. Separate notes examine permanently missing two-bit masks, recurrent monochromatic masks, and the exact row-layer greedy transition. No implication from these partial results to full surjectivity has been proved.
