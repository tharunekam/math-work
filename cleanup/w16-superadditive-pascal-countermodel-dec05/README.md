# A Ramsey Pascal countermodel with both exact concatenation lower bounds

Independent follow-up to [math-work PR 243](https://github.com/tharunekam/math-work/pull/243), pinned at 3deebfe2739c5f79d6a4e090003cab4b1a7997d1. This scope strengthens the written arithmetic countermodel, not the active W16 graph/cluster proof. The W16 branch and its ownership are unchanged.

## Result

For any fixed M>=2, there exists a symmetric nondecreasing integer array U(k,l), k,l>=1, which agrees with the true classical Ramsey array R(k,l) whenever min(k,l)<=M, has the elementary product lower bound and the Pascal upper recurrence, and additionally satisfies BOTH exact Ramsey concatenation inequalities for all positive indices:

    U(k1+k2-1,l) >= U(k1,l)+U(k2,l)-1,
    U(k,l1+l2-1) >= U(k,l1)+U(k,l2)-1.

It also retains the precise near-diagonal rate bound: for every 0<=s(n)=o(n), eventually U(n,n)<=2^s(n) U(n-s(n),n). Nevertheless its diagonal roots have distinct limiting endpoints (7/4)^(2/3) and (7/4)^(5/6), both strictly between sqrt(2) and 2. Thus even both natural lower concatenation inequalities do not repair the insufficiency of the previous recurrence model. The proof below is written mathematics; the separate finite replay uses a binomial surrogate, and the Lean file isolates the abstract induction steps for hosted verification.

## Base Pascal array

Use shifted coordinates x=k-1,y=l-1 and A(x,y)=R(x+1,y+1)-1. Its axes are zero. It is separately superadditive: take avoiding graphs of orders A(a,y), A(b,y), make all cross edges red, and obtain a graph avoiding red K_(a+b+1) and blue K_(y+1). The analogous blue join proves the other inequality. This is an unconditional finite construction, including zero-sized blocks.

Let f be the integer function of PR 243: for N=4^j, N<=t<=4N,

    f(t)=2(N-1)/3+min(t-N,N)+floor(max(t-2N,0)/2).

It is well-defined at endpoints, has increments 0 or 1, and f(N)/N -> 2/3 and f(2N)/(2N) -> 5/6 along these geometric indices. These are its exact lower and upper asymptotic rates (the first segment's normalized rate increases, and the second decreases up to a floor error <=1/t). In particular f(t)>=2t/3-O(1). Set c=7/4 and

    E(t)=ceil(c^f(t))-1,
    V(x,y)=max(x*y,A(min(x,M-1),y),A(x,min(y,M-1)),
               E(max(1,min(x,y)-M+2))).

The axes of V are zero; V is symmetric and monotone. Each term obeys V(x,y)<=V(x-1,y)+V(x,y-1)+1 when x,y>=1. For the clamped true-Ramsey components this follows from the true recurrence or the unchanged predecessor. For xy it follows from (x-1)(y-1)>=0. The exponential component is unchanged in at least one predecessor off the diagonal. On the diagonal use ceil(c^f(t))<=2ceil(c^f(t-1)), since c<=2. The finite maximum preserves the inequality. On the prescribed strips V=A: the product xy<=A by the disjoint-cliques construction, one clamped term equals A, the other is <=A, and E(1)=0.

## Exact guillotine closure

Define W on the axes as zero. For x,y>=1 define by recursion on x+y

    W(x,y) = max(V(x,y),
                 max_{1<=a<x}[W(a,y)+W(x-a,y)],
                 max_{1<=b<y}[W(x,b)+W(x,y-b)]),

with empty maxima zero. Equivalently W is the maximum total V-weight of a partition of the integer x-by-y rectangle into positive integer rectangles by recursive straight full cuts (guillotine tilings). Finiteness follows by induction on x+y. The recurrence gives separate superadditivity, hence monotonicity; symmetry follows by transposing cuts. It also yields

    V(x,y)<=W(x,y)<=x*y*V(x,y)   (x,y>=1),

because every leaf has area at least one and both side lengths no larger than those of the full rectangle. On either prescribed boundary strip, every recursive subrectangle stays on that strip. All leaf weights there equal A. By separate superadditivity of A the total is <=A(x,y); the one-leaf tiling gives equality. Thus W=A on the exact strips, including both axes.

**Pascal preservation.** Induct on x+y to show W(x,y)<=W(x-1,y)+W(x,y-1)+1 for x,y>=1. If the maximizing term is V, use its Pascal inequality and V<=W. If it is a vertical split x=a+b, apply the induction hypothesis only to the first child:

    W(x,y)=W(a,y)+W(b,y)
      <=W(a-1,y)+W(a,y-1)+1+W(b,y)
      <=W(x-1,y)+W(x,y-1)+1.

The second line uses the first-coordinate superadditivity at a-1,b, including the zero case, and monotonicity in the first coordinate. The horizontal split is the transpose. This gives the full exact recurrence, not a polynomial-loss approximation. Its axes and Pascal's binomial identity imply W(x,y)+1<=binom(x+y,x).

Set U(k,l)=1+W(k-1,l-1). All finite claims now follow, including the two shifted concatenation inequalities and the exact Ramsey strips. On the diagonal the three nonexponential base terms are bounded by O_M(n^max(2,M-1)) using the classical binomial bound on the strips. The exponential term eventually dominates V(n-1,n-1), and W/V lies between 1 and (n-1)^2. The polynomial factor has nth root tending to 1. The fixed shift in f does not change its endpoints, so the lower and upper limiting roots of U are c^(2/3), c^(5/6). The first exceeds sqrt(2) since c^4>8; the second is less than 2 since c<2.

## Retaining the exact one-coordinate rate bound after closure

A polynomial comparison alone cannot prove the stated bound for s=1. The following deletion argument does.

Fix x,y<=n with x-1>=n/2-1 and y>=n/2-1. Take a maximizing guillotine tiling of the x-by-y rectangle and delete its leftmost unit column. The surviving positive rectangles form a guillotine tiling of (x-1)-by-y: recursively restrict every cut, discarding empty children or cuts that become trivial. At most y leaves are affected, as their vertical projections partition the removed column. An affected a-by-b leaf becomes (a-1)-by-b or disappears.

Choose q=19/10. For every affected leaf either its weight is O_M(n^d), d=max(2,M-1), or it is an exponential term satisfying

    V(a,b) <= q V(a-1,b).

Indeed if a clamped Ramsey term or the product realizes V, it has the stated polynomial bound. If E(t) realizes V, deletion lowers t by at most one. If f(t-1)<5 (or t=1), E(t) is bounded by a fixed constant. Otherwise, with z=c^f(t-1)>=c^5, E(t)<=c z and E(t-1)>=z-1, so E(t)/E(t-1)<=c z/(z-1)<=c*c^5/(c^5-1)<q. The new leaf has weight at least E(t-1), and a=1 cannot occur in this large-exponential case. Unaffected leaves retain their entire weights and therefore obey the factor q bound too.

Summing leaf contributions and using maximality on the smaller rectangle yields

    W(x,y) <= q W(x-1,y)+O_M(n^(d+1)).

The error constant is uniform in these comparable x,y. Here W(x-1,y)>=V(x-1,y) grows exponentially in n, from f(t)>=2t/3-O(1), because min(x-1,y)>=n/2-1. Thus for all sufficiently large n, uniformly in this square range, W(x,y)+1<=2(W(x-1,y)+1). For s(n)=o(n), iterate this exact factor bound at y=n-1 from x=n-1 down to x=n-s(n)-1. All the indices are in the comparable range eventually. This proves the original near-diagonal inequality without an accumulating polynomial loss. Transpose for the other coordinate.

## Limitations and next use

This construction is an arithmetic countermodel, not an actual family of extremal Ramsey graphs. It does not preserve all possible graph products (e.g. multiplicative clique-size composition), the full coupled-moment inequality, or all off-diagonal asymptotic estimates. It does show that adding the exact standard additive two-block graph construction to the previous arithmetic axioms cannot force convergence. The remaining approach must exploit a stronger graph-specific cross-scale relation. The parent remains open and no upstream root filing is made.

The finite replay checks the guillotine DP for three strip widths with A(x,y)=binom(x+y,x)-1 as a surrogate. It verifies the two concatenation inequalities, exact strip identities, Pascal, the envelope bounds and the finite near-diagonal factor checks. It is not a test of actual unknown Ramsey values. The abstract Lean induction candidates are separate from the written asymptotic proof.
