# Repeated exterior orbit labels in every remaining gamma-zero profile

Conditional on the regular ternary translation geometry (2187,3,27), residual elementary-nine normal form (beta,gamma)=(0,0). This extends RANK-ONE-SPECIAL-CHART-PACKING.md and NO-WJ15.md beyond A=3. The registered root remains open.

## A rank-one free host disjoint from H cannot have zero r-functional

Let a free rank-one host U be disjoint from H. Its E-intersection graph projects isomorphically onto the u-space. The nine normalized exterior points have orbit labels
    (c,d)=(h0+L(u)+u^2/t,d0+ell(u)), u in F9,
where L,ell are F3-linear. Suppose ell=0. For every fixed nonzero z in F9, equal labels at u and u+z are equivalent to L(z)+(2uz+z^2)/t=0, which has exactly one solution u. Reversing the ordered pair gives the unique solution for -z. Thus the equivalence classes of equal labels contain exactly four unordered collision pairs, one for each projective z direction.

Every collision endpoint must be a short direction of U, because two distinct nonshort points of a free representative in one point orbit would make their translated incidence families double-cover a nonshort point. But U has only four shorts. The number of unordered equal-label pairs on at most four endpoints can only be 0,1,2,3 or 6, by partitioning those endpoints into equivalence classes; it cannot be four. Contradiction. Therefore ell is nonzero, in every case, including A=0.

It follows by the earlier graph proof that there is exactly one repeated exterior label, and the other seven labels are distinct. Both points of the repeated pair are short. The remaining two shorts occupy distinct labels. Hence the chart of this rank-one free host must contain at least three selected short orbits and is large. A free rank-one host meeting H also requires three distinct exterior short orbits and hence a large chart, by the fixed-H-short intersection argument. Thus **every free rank-one host orbit lies in a large chart**, even in the A=0,B=1 case. In particular the special chart of the 72-profile invariant-pencil theorem must be one of the two large directions.

For an independent finite check of the zero-functional collision count, the following Python code was executed with version 3.13.5 and exit zero:
    from itertools import product
    from collections import Counter
    F=list(product(range(3),repeat=2))
    add=lambda a,b:tuple((x+y)%3 for x,y in zip(a,b))
    sm=lambda a,n:tuple(x*n%3 for x in a)
    mul=lambda a,b:((a[0]*b[0]-a[1]*b[1])%3,(a[0]*b[1]+a[1]*b[0])%3)
    for t in [(1,0),(0,1),(1,1),(1,2)]:
        inv=next(x for x in F if mul(t,x)==(1,0));hist=Counter()
        for a,b in product(F,repeat=2):
            labels=Counter(add(add(sm(a,u[0]),sm(b,u[1])),mul(inv,mul(u,u))) for u in F)
            assert sum(n*(n-1)//2 for n in labels.values())==4
            hist[tuple(sorted(labels.values()))]+=1
        assert hist=={(1,2,2,2,2):9,(1,1,1,1,2,3):72}
        print(t,hist)
In all four charts, the collision classes require either eight or five short points, both impossible. The algebraic proof does not depend on this enumeration.

## Free rank-two hosts disjoint from H, with E-key r=0

Let U now have rank-two projection onto T, be disjoint from H and have trivial K-stabilizer. Then U intersect E is a one-dimensional non-H direction spanned by p=(h_p,r_p,z,0), z!=0. If r_p!=0, the three exterior representatives in each chart have distinct r labels, and hence their point-orbit labels are distinct.

Suppose instead r_p=0. Choose a linear section of the t-projection, x(t)=(h(t),r(t),u(t),t). In any fixed projective chart t, the three normalized exterior points are x(t)+j p, j in F3. Their c labels have the form A_t+B_t j+C_t j^2, with
    C_t=z^2/t != 0,
    B_t=h_p+2u(t)z/t.
The r labels are all r(t). Repetition occurs exactly when B_t/C_t belongs to F3: a quadratic on F3 with nonzero leading coefficient takes two distinct values if its linear coefficient is an F3-multiple of its leading coefficient, and otherwise three distinct values. In the repeated case there is one equal pair, and the third label differs from the repeated one along [C_t].

The ratio B_t/C_t=(h_p t+2u(t)z)/z^2 is F3-linear as a function of the vector t. Its composite with the quotient F9/F3 is an F3-linear map from a two-space to a one-space. If this map is zero, all four projective t charts have a repeated pair. Every pair must be short by nonshort uniqueness and freeness, forcing eight short points in U, impossible. Therefore the map is nonzero and its kernel is exactly one projective t direction. We conclude:

**Every free rank-two host disjoint from H with E-key r=0 has exactly one repeated exterior label, in exactly one of the four charts.** Both members of that pair are short and the third point of that projective-chart line is nonshort. The repeated label has weight at least one. Its difference from the third label is along [z^2/t]. All other exterior labels of U are distinct.

In contrast, any free host meeting H cannot have a repeated exterior label because its fixed H short and a repeated exterior point would give two shared points between distinct translates. The preceding cases and the rank-one graph theorem therefore account for every repeated exterior label of a free host orbit in the residual model.

## Exact remaining r=0 orbit counts

The four projective u-directions give four E-keys with r=0. Each of the A stabilized host orbits consumes one distinct such key. Every free rank-one host orbit consumes exactly one r=0 key: if it meets H outside J it consumes all three keys in a single u-direction; if it is disjoint from H its nonzero ell graph consumes the unique r=0 key of ker ell. Every remaining r=0 key belongs to a free rank-two orbit disjoint from H. Therefore the number of these last orbits is 4-A-F_rank1, where F_rank1=B-A/3. With W_J=6 the four remaining parameter rows give:
    (A,B)=(0,1): 3 such rank-two orbits;
    (A,B)=(0,2): 2;
    (A,B)=(3,1): 1;
    (A,B)=(3,2): 0.
Each requires one repeated exterior label in its unique repetition chart. Each such orbit occupies a unique invariant hyperplane r=lambda(t), as does every free rank-two host through J. No rank-one free host occupies such a hyperplane: for a host meeting H this follows from its outside-J fixed short, while for a disjoint host it follows from ell!=0 on E. These counts agree with the affine pencil inversion values of |K0| and now give the precise geometric interpretation of its occupied free-orbit hyperplanes.

This is a mathematical deduction with an independently executed finite check of the rank-one collision count, not a complete root solution or a Lean-kernel result. No other worker or construction reservation changes.
