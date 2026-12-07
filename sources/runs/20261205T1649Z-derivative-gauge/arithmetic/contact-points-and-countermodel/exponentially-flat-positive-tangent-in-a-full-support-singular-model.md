# Exponentially flat positive tangency with sparse supporting points in an explicit singular distribution

This countermodel tests whether full support, singularity, positive differentiability at a point, and the global \(O(H/\log H)\) mesh bound for uniform supporting classes alone can contradict one another. They coexist, even with exponentially small tangency error. The measure below is an explicit binary-digit distribution pasted on both sides of one interior point. It is not the Euler law.

## The singular building block

On \([0,1]\) let \(Z=\sum_{j\ge1}2^{-j}D_j\) for independent Bernoulli bits of means \(1/(j+1)\). This law is nonatomic and has full support. In fact a level-\(n\) dyadic word with ones in \(S\) has exact mass
\[
                \frac1{n+1}\prod_{j\in S}\frac1j.                      \tag{1}
\]
The largest atom of a finite prefix tends to zero; dyadic ambiguity has probability zero. All finite words have positive probability. Its typical asymptotic digit frequency is zero (e.g. the expected counts are \(O(\log n)\), so Markov and Borel--Cantelli along \(n=2^k\), followed by interpolation, suffice); Lebesgue-almost every binary expansion has frequency \(1/2\). The law is singular and its CDF \(B\) is continuous strictly increasing.

For each fixed \(c>0,\epsilon>0\), a length-\(s\) mesh meets at most \(O_{\epsilon,c}(s^{-\epsilon})\) cells containing centres \(y\) whose right interval of length \(s\) has mass \(\ge cs\). To see this, use a comparable dyadic mesh; each right interval meets at most a fixed number of dyadic cells. For any one of mass \(\ge c'2^{-n}\), formula (1) gives \(\sum_{j\in S}\log j\le n\log2+O_c(1)\), hence \(|S|\le\sqrt n+O_c(n/\log n)\). The number of such words is \(\exp(o_c(n))\) by the elementary binomial entropy bound. Enlarging neighboring cells changes only a fixed factor. This bound also works on any translated or scaled mesh by the same finite overlap.

## Pasting at a finite positive derivative

Set \(x_0=1/2,\ t_n=(5\log(n+1))^{-1}\), \(n\ge1\), and partition \([x_0-t_1,x_0+t_1]\setminus\{x_0\}\) into the adjacent positive and negative blocks with radii \(t_{n+1},t_n\). Add one outer block on each side to reach \([0,1]\). On each block \([u,u+w]\), put \(F(u+sw)=u+wB(s)\), \(0\le s\le1\); set \(F(x_0)=x_0\). Countable additivity gives a probability whose restriction to each block is a scaled copy of the singular law and whose mass at \(x_0\) vanishes. Thus \(F\) is continuous strictly increasing and singular, with full support. At each junction its value equals the identity. Inside block \(n\),
\[
 |F(z)-z|\le t_n-t_{n+1}\asymp 1/[n\log^2(n+1)].
\]
For \(r\) between \(t_{n+1}\) and \(t_n\), every intersected central block has index at least \(n\). Consequently \(\sup_{|z-x_0|\le r}|F(z)-z|\ll r^2\exp(-1/(5r))\) by the displayed formula and the bounded ratio of \(n+1,n+2\). In particular \(F'(x_0)=1\), with Peano expansions of every order having just the identity term.

Nevertheless for any fixed \(c>0,h_0>0\), the set of all \(y\) satisfying \(F(y+s)-F(y)\ge cs\) for \(0<s<h_0\) meets at most \(O_c(H/\log H)\) cells of length \(h=1/H\) for small \(h\); this includes every uniformly right-supporting class. Write \(L=\log H\). The blocks of width \(w_n\ge h\) have \(n\le N\asymp H/L^2\), by the width estimate, and the remaining central region has radius \(O(1/L)\), costing \(O(H/L)\) cells. For each of the \(O(N)\) large blocks, allow \(O(1)\) boundary cells and their neighbors to account for straddling right windows. In its interior apply (1) at relative width \(h/w_n\) to get \(O_{\epsilon,c}((Hw_n)^\epsilon)\) cells. At any fixed \(0<\epsilon<1\), summing gives \(O_c(H/L^2)\) since \(\sum_{n\le N} n^{-\epsilon}(\log(n+1))^{-2\epsilon}\ll_\epsilon N^{1-\epsilon}(\log(N+1))^{-2\epsilon}\). The two fixed outer blocks add \(O_{\epsilon,c}(H^\epsilon)\). Constants and a start scale may depend on the uniform class.

Indeed the genuine positive-slope local minima have Hausdorff dimension zero in this example. Away from junctions and \(x_0\), each lies in a single scaled block and has a positive right lower mass bound at every sufficiently small scale. The first section gives upper box dimension zero on classes with uniform bound and start scale; take the countable union over classes and blocks and add the countable junctions. Thus a single finite positive derivative can force many nearby supporting minima while all such minima still form a Hausdorff-dimension-zero set. The local and polynomial obstructions proved for the actual Euler law use additional arithmetic, and the general countermodel does not transfer to it.
