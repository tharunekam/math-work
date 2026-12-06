# Simultaneous covered restrictions from one-sided face totals

Fix \(K\ge1\) and any \(K\) square-free graphs \(H_1,\ldots,H_K\) on the same cube. Write \(L(F)=\sum_i |H_i\cap F|\) for an actual geometric square, and let \(\delta=\Pr[L(F)<2K]\). If \(\delta\to0\) as the dimension grows, there are coordinate subcubes of dimension tending to infinity on which all the graphs are covered and every square has total exactly \(2K\). On the selected \(k\)-cube every graph has density in
\[
 \left[\tfrac12-\frac{K-1}{2\sqrt{k}},\
       \tfrac12+\frac{1}{2\sqrt{k}}\right].
\]
For isometric copies these are genuine coordinate restrictions of the original graph, one for each isometry. This uses only the frequency of square totals *below* the middle. No approximation to the global edge-load array is needed, and totals above the middle are unrestricted in the hypothesis.

Here and below the constants may depend on \(K\) and the requested dimension. Put \(S_d=\binom d2 2^{d-2}\), the number of squares. For every \(k\ge2\) there is a finite \(M=M(K,k)\) such that, in dimension \(n\ge M\), a uniformly random labelled \(k\)-face meets all the conclusions with probability at least
\[
             \frac{(1-S_M\delta)_+}{\binom{M}{k}2^{M-k}}.       \tag{1}
\]
In particular an aggregate that is everywhere middle, even at positive limiting vacancy in each input, has a positive frequency of these actual \(k\)-faces at every fixed \(k\).

## Restriction and counting proof

The ordered-template inequality in *ordered_vacancy_price.md* applies on an ordered \(m\)-cube when each edge bit depends only on the numbers of occupied base coordinates before and after its direction, using one table for the graph. In a square-free such graph it gives
\[
                2p+v\le1+\alpha_m,\qquad
                \alpha_m=\frac{2(1-2^{1-m})}{m-1}.               \tag{2}
\]
Different graphs may use different tables. A finite ordered Ramsey extraction gives an \(m\)-dimensional face simultaneously of this form for any \(K\) graphs on a sufficiently large \(M\)-cube. To see this, order the \(M\) axes and fix a base vertex. Colour each \(r\)-element subset \(S\) by an \(r\)-tuple of \(K\) bits per entry: for its \(j\)th ordered element \(a\), record every graph's edge in direction \(a\) at the vertex obtained by moving from the base in \(S\setminus\{a\}\). Applying the ordinary finite uniform hypergraph Ramsey theorem successively for \(r=1,\ldots,m\) gives \(m\) axes homogeneous at all these subset sizes. For an edge in their coordinate cube, take \(S\) to consist of its direction and the other coordinates differing from the base. Its size and its marked rank determine the edge bit, exactly as required in (2). This is an existence bound with no effective small-dimension claim.

Choose \(m\ge k\) with \(2K\alpha_m S_k<1\), then take the preceding Ramsey dimension \(M\). A random ambient \(M\)-face contains no undermiddle face with probability at least \(1-S_M\delta\). On the ordered \(m\)-cube inside any such face, set \(D=L-2K\ge0\) and let \(e(F)\) count how many graphs are empty on \(F\). Summing (2) uses the exact identity
\[
       \frac12\mathbb E D+\mathbb E e
            =\sum_i(2p_i+v_i-1)\le K\alpha_m.
\]
Both terms on the left are nonnegative. The fraction of squares where \(D>0\) or \(e>0\) is therefore at most \(2K\alpha_m\), since \(D\) and \(e\) are integers. A uniformly random further \(k\)-face contains fewer than one such square in expectation. Some \(k\)-face has none. There are \(\binom Mk2^{M-k}\) possible \(k\)-faces in each \(M\)-face, which gives (1) by composing the two uniform restriction laws. Taking successive \(k\) and applying the finite bound eventually at each \(k\) gives the growing-dimensional statement.

On a clean \(k\)-face the average of the \(K\) densities is exactly \(1/2\). For each single covered, square-free graph the signed-row Gram bound gives \(p_i\le1/2+1/(2\sqrt k)\): average the product of two incident signed edges around their four corners; its value is zero or minus one for face sizes 1, 2, 3. Hence the expected square of the sum of the \(k\) incident edge signs is at most \(k\). Cauchy proves the cap, and the other \(K-1\) caps give the claimed individual lower bounds.

## Uniform total obstructions and copy weights

Even without a hypothesis on \(\delta\), a positive fraction \(c_K\) of all squares satisfies \(L(F)\le2K\). Choose \(m\) with \(K\alpha_m<1/2\) and its Ramsey dimension \(M\). If a coordinate \(M\)-cube had every total at least \(2K+1\), its ordered \(m\)-face would have \(\mathbb E D/2\ge1/2\), contrary to (2). Thus one can take \(c_K=1/S_M\). In particular an ensemble of any fixed number of isometries of a superhalf family cannot have all square totals concentrated at an integer strictly larger than \(2K\) with vanishing exceptional frequency.

Given fixed positive weights \(w_i\) summing to one, the same extraction applies with \(L_w=\sum_i w_i|H_i\cap F|\), middle value two, and \(\delta_w=\Pr[L_w<2]\). The finite positive excess gap \(\min\{\sum_i w_i u_i-2:u_i\in\{0,1,2,3\},\ \sum_i w_i u_i>2\}\) and \(\min_i w_i\) replace the integer gaps on a jointly ordered face. The weighted mean density on a clean face equals one half; its \(i\)th density deficit is at most \((1-w_i)/(2w_i\sqrt k)\). These conclusions address actual subcubes. The number of copies is fixed before taking the cofinal limit; the uniform Ramsey bound does not give a dimension-uniform conclusion for arbitrary diverging copy counts.

The replay checks the summed price and the integer exceptional-square bound for 247,590 pairs of ordered square-free templates in dimensions two through five. All pairs through dimension four are included. It also checks the uniform restriction composition for all fifteen pairs of dimensions \(2\le k\le m\le6\). The finite computations do not estimate the Ramsey threshold.

For \(K\le3\) there is a dimension-explicit alternative to the Ramsey lower bound on \(\delta_0=\Pr[L\le2K]\). If any fixed constituent is empty, then \(L\le3(K-1)\le2K\), so \(v_i\le\delta_0\). Its signed-row Gram identity bounds \((2p_i-1)^2\le1/n+(1-1/n)v_i\): around a face the average signed incident-product is \(+1\) on an empty square, \(-1\) on an opposite-two square, and zero on the other possible square-free faces. Nonnegativity of \(L\) and integrality on the complementary event give \(\mathbb E L\ge(2K+1)(1-\delta_0)\). Hence
\[
       \frac{[1-(2K+1)\delta_0]_+^2}{4K^2}
                    \le\frac1n+\left(1-\frac1n\right)\delta_0.
\]
It follows that \(\liminf\delta_0\ge(2K+1)^{-2}\), including \(1/49\) for three copies. No restrictions on relative isometries are used.
