# Removing a conic can destroy Ω(n log n) four-point lines

For every integer m≥0 put D=3^(2m+1). Take both points (x,x²) and (x,x²+4D) at every integer x from −2D to 2D. There are n=8D+2 points. Any nonvertical line meets each parabola at most twice, and every vertical line meets their union in at most two points. Every four-point line therefore has exactly two points on each parabola. Removing either parabola destroys all four-point lines and leaves no collinear triple at all.

For i from 0 through m write u=3^(2m+1−i), v=3^i, a=u+v and b=u−v. Here u>v and a²−b²=4uv=4D. For every integer t from 0 through D−1, the line

    y = 2tx + a² − t²

meets the lower parabola at x=t−a,t+a and the upper at x=t−b,t+b. All four coordinates are in the chosen interval. Indeed a=u+v≤uv+1=D+1, because (u−1)(v−1)≥0. Thus −2D≤−a≤t−a and t+a≤2D. The four points are distinct because a>b>0.

The slope recovers t, and its intercept then recovers a. The a-values strictly decrease as i increases from 0 to m: multiplying the difference between consecutive terms by 3 gives 2u−6v=2v(3^(2m+1−2i)−3)>0 for i<m. These formulas give D(m+1) distinct four-point lines. Since log D=(2m+1)log 3, this is Ω(n log n). Dilating the two coordinates affinely can fix the two parabolas independent of m.

This family invalidates a deletion rule requiring any fixed positive proportion of four-point lines to survive as residual triples, and it invalidates a uniform O(n) allowance for lines split two and two. Its density t₄/n² can still tend to zero; it does not refute Green 69, Green 71 or the worker's unrestricted target.

The companion Python check enumerates all secants of the lower parabola, solves their intersections with the upper parabola by exact integer discriminants, and verifies containment of each parametrized subfamily.
