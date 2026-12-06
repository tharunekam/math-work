# A countermodel preserving the lexicographic-product lower inequality as well

This is a second, stronger-in-a-different-direction construction. It preserves the exact true Ramsey boundary strips of width 2 (not arbitrary M), both additive concatenations, AND the full two-coordinate multiplicative lower inequality. It is independent of the guillotine closure and has an explicit closed form.

In shifted coordinates A(x,y)=R(x+1,y+1)-1, lexicographic products of two Ramsey avoiders give

    A(ac,bd) >= A(a,b) A(c,d).

Indeed take a first coloring with no red clique larger than a and no blue clique larger than b; replace each vertex by a copy of a second coloring with the corresponding caps c,d; between copies use the first coloring. A red clique meets at most a copies and at most c vertices per copy, and the blue argument is identical. This proves the inequality for all positive a,b,c,d, with zero cases immediate.

The following purely arithmetic array obeys this exact inequality while its diagonal roots still oscillate. Let f be the explicit integer function in README.md, c=7/4,

    g(m)=f(max(1,m-6)),
    h(m)=c^g(m),
    W(x,y)=floor(x*y*h(min(x,y))),
    U(k,l)=1+W(k-1,l-1).

For m<=7, g(m)=0. The function g is nondecreasing with increments 0 or 1. For every x,y, W>=xy, W is symmetric, and W is separately superadditive: when x=a+b, h(min(x,y)) is at least each of h(min(a,y)) and h(min(b,y)), and floor(P+Q)>=floor(P)+floor(Q). Transposition gives the other coordinate. Axes are zero. For min(x,y)=1, W=xy, exactly the true shifted Ramsey value, since R(2,l)=l.

## Exact Pascal inequality

Write H(x,y)=xy h(min(x,y)). If x=1 or y=1, W=xy and the Pascal inequality with +1 holds directly, including the axes. Otherwise, when 2<=x<y,

    H(x,y)-H(x,y-1)=x h(x)
       <=(x-1)y h(x-1)=H(x-1,y).

Here h(x)/h(x-1)<=7/4, and for x>=3 the required ratio bound (x-1)y/x is at least x-1/x>=8/3. For x=2 the ratio is exactly 1 and the bound is at least 3/2. The transpose covers x>y. On x=y>=2, we need h(x)/h(x-1)<=2-2/x. Up to x=7 the ratio is 1, and from x=8 onward the bound is at least 7/4. Thus H(x,y)<=H(x-1,y)+H(x,y-1) whenever both coordinates are at least 2. Taking floors gives W(x,y)<=W(x-1,y)+W(x,y-1)+1. The axes and the exact Pascal bound imply U<=the classical binomial bound.

## The full lexicographic-product inequality

For all positive integers m,n,

    g(mn)>=g(m)+g(n).

If either factor is <=7, this follows by monotonicity since that factor's g is zero. Otherwise m,n>=8. The explicit f gives (2/3)t-2<=f(t)<=(5/6)t for t>=1. Consequently

    g(mn) >= (2/3)mn-6,
    g(m)+g(n) <= (5/6)(m+n)-10.

Since mn>=2(m+n) for m,n>=8, the first right-hand side is at least the second. Thus h(mn)>=h(m)h(n). For arbitrary positive a,b,c,d let m=min(a,b), n=min(c,d). Then min(ac,bd)>=mn, so

    H(ac,bd)>=H(a,b)H(c,d).

Because W is the floor of nonnegative H and the product of two integer floors is an integer <=the real product, W(ac,bd)>=W(a,b)W(c,d). This is the exact lexicographic-product inequality on all off-diagonal and diagonal indices, not merely along squares or balanced products. Zero cases are immediate.

## Exact unit decrement and oscillation

For every x>=8 and y>=1,

    H(x,y) <= (7/4) x/(x-1) H(x-1,y) <= 2 H(x-1,y).

Floor(2z)<=2floor(z)+1 for z>=0, hence W(x,y)+1<=2(W(x-1,y)+1). This holds globally once the decremented coordinate is at least 8, not just in a comparable-size region. Iteration proves every sublinear near-diagonal rate inequality. Transpose for the other coordinate.

Finally on the diagonal, W(n-1,n-1) is the floor of (n-1)^2 c^f(max(1,n-7)). The polynomial prefactor, the bounded shift in f, and the floor have no effect on its normalized logarithmic endpoints. The diagonal roots of U have lower limit c^(2/3) and upper limit c^(5/6). These are distinct.

Thus even full additive and multiplicative graph-composition inequalities, exact width-two infinite Ramsey strips, the classical Pascal upper bounds, and uniformly bounded one-coordinate ratios cannot force diagonal Ramsey convergence. The arbitrary-width guillotine result in README.md gives a complementary stronger strip property but does not claim the product property. Neither arithmetic array is a family of actual extremal graphs, nor is either a disproof of Erdős 77. The missing ingredient remains a graph-specific relation not captured by these standard composition bounds. The proof here is written mathematics, not Lean-verified.

The companion exact Python replay uses the explicit rational expression for H. It checks the two lower composition inequalities (including all product factorizations of each tested coordinate), the Pascal inequality, binomial bound, exact width-two strips, the unit decrement bound, and the auxiliary g-product inequality.
