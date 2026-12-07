# Exclusion of the final six-active orientations

There is no wall-free perturbative minimizing sequence with three strict active vertices in each part of a coefficient-eight violation. The argument uses the 3,305-orientation enumeration in SIX_ACTIVE_FINITE_ROSTER.md, the reduction to 755 in SIX_ACTIVE_VARIANCE_PRICES.md and the reduction to 46 in ACTIVE_DOUBLETONS.md. The final 46 all fail the square and stationary test below. Each part of a generic violating sequence has at least three strict active vertices, so at least seven strict active vertices in total would be required. A wall can appear at the unperturbed limit. Larger generic active counts and the unrestricted block inequality remain open.

## The missing doubleton

Each remaining high side A has mass \(A>11/5\) and exactly six signatures. Write the weights of its singleton signatures as \(x,y,z\), naming the absent doubleton \(xy\); both \(xz\), \(yz\) and the tripleton are present. In the notation below \(p_{xz}\) denotes the weight of the doubleton, while \(x y\) without a subscript denotes the ordinary product. At the unperturbed limiting minimum put \(k=3Z_A/4<1/4\). The positive kernel curvature from ACTIVE_DOUBLETONS.md forces a selected AAB face joining any two disjoint signatures whose union also occurs. Their weight product is consequently at most k. This gives \(xz\le k,\ yz\le k,\ y p_{xz}\le k,\ x p_{yz}\le k\). Here the latter two unions produce the tripleton.

If \(xy\le k\) as well, the three-product proof bounds the entire high side by \(13/6\), which contradicts its mass. Hence \(xy>k\); no selected face can contain these two A vertices, since its middle vertex would have marginal at least \(xy>3Z_A/4\). Every square on both x and y therefore has a selected face with both opposite vertices as endpoints and x or y as middle.

Choose a pair \(b,d\) of opposite vertices for which the square has order \(x\to b\to y\to d\to x\). Let \(E_{bd}\) be the mass, at the limit, of the A strict-active labels of the generic sequence distinguishing b and d. The pair variation \(e_b-e_d\) at each smooth perturbed minimum gives \(8M_{bd}<3E_{bd}\) there: opposite residuals contribute \(3E_{bd}\) to the quadratic coefficient, the selected same-part pairs contribute \(-8M_{bd}\), and the Hessian is positive definite. Taking the limit gives \(8M_{bd}\le3E_{bd}\); a new limit wall contributes no extra term to this inequality from the sequence. The required selected face implies \(M_{bd}\ge\min(x,y)\).

In every one of the 46 cases the supplied witness names b,d with **only one** marked active distinguishing vertex, the singleton of numeric label 2, one of x,y. It must be the heavier one because the smaller positive weight cannot be at most three eighths of itself. Call the heavier one y, so \(x\le3y/8\). The outgoing marked z row covers exactly the four high atoms other than x,y. It has mass at most one, so \(x+y>6/5\) and \(y>48/55>4/5\). Thus \(z\) and \(p_{xz}\) are each below \(5/16\) by their products with y. The marked y row has outgoing mass \(y+p_{yz}+p_{123}\le1\). Therefore
\[
 A\le1+x+z+p_{xz}<1+3/8+5/16+5/16=2,
\]
which contradicts \(A>11/5\).

## A separating-mass condition without a restriction on the other support

The calculation gives a condition beyond the enumerated case. In the same six-signature high part with just three marked active *opposite* rows, let \(x\le y\). The number of marked active vertices within A can be arbitrary. Every reversed opposite pair b,d as above must satisfy \(E_{bd}>x+y+1/10\). Otherwise the pair Hessian gives \(x\le3y/5+3/50\). Since \(x+y>6/5\), \(y>57/80>7/10\). With \(y\le1\), the bounds on z and the xz doubleton now give
\[
 A<1+x+1/(2y)\le1+3y/5+3/50+1/(2y)<11/5 .
\]
The last inequality follows from \(30y^2-57y+25=(y-7/10)(30y-36)-1/5<0\). This condition still applies when the x and y labels are both marked active.

## Replay

Run node verify_six_active_terminal.mjs with six-active-doubleton-residual.tsv (Git blob 4d85ffbddca0b09dcf8973fc264a68e7cca03d41) and six-active-terminal-witnesses.tsv. The program recovers every incidence row, verifies both signature collections, checks all four arcs of each displayed square and confirms that the two opposite incidence signatures differ at exactly the bit of the claimed singleton. The 46 witnesses use local vertex indices b,d on the opposite side; x,y,z are signature masks on the high side and active_index_y is its zero-based index among its three marked vertices.
