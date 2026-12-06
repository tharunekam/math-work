# Uniform local pattern laws after conditioning on linear measurements

Consider a square-free spanning subgraph \(H\) of \(Q_n=\mathbb F_2^n\). Fix an integer \(k\ge1\). At a vertex \(x\) and an ordered tuple \(I\) of \(k\) distinct axes, record the labelled edge pattern on the \(k\)-face rooted at \(x\). Let \(M_H\) be its law when \(x\) and \(I\) are uniform and independent. All distances below are total variation. The construction refines the isometric gluing argument in *projection_local_prices.md*.

Fix \(0\le d<L\le n\), let \(b\) be the largest odd integer at most \(n/L\), and put \(N_k=2^{k2^{k-1}}\). For \(j\ge0\) define \(c_j=2^{-j}\binom{j}{\lfloor j/2\rfloor}\), including \(c_0=1\). Write
\[
 t=\sqrt{\frac{\log(4(d+1))+((n+1)d+N_k)\log 2+k\log n}
                      {2\cdot 2^{L-d}}},\quad
 \eta=k(2k+1)c_b,\quad
 \eta_d=k(2k+d+1)c_{\max(0,b-d)} .
\]
There is a square-free \(G\subseteq Q_n\) with the following simultaneous properties for every ordered \(I\).

* For every nonempty affine subspace \(A\) of codimension at most \(d\), the pattern law in \(G\) on uniform \(x\in A\) is within \(t+\eta_d\) of \(M_H\).
* For every linear map of rank at most \(d\), the uniform average over its output fibers of the same distances is at most \(t+\eta\). For fibers partitioning a prescribed affine subspace of codimension \(s\), with each fiber still of ambient codimension at most \(d\), this bound becomes \(t+2^s\eta\).

For any prescribed sequence \(d=o(n)\), taking \(L=d+\lceil4\log_2 n\rceil\) gives \(t+\eta=o(1)\). For \(d=o(n^{1/3})\), it also gives \(t+\eta_d=o(1)\). The sharper estimate below gives vanishing worst-fiber error throughout \(d=o(\sqrt n)\). These assertions concern a single graph per dimension, simultaneously for all indicated measurements and directions. The rank allowance is fixed before choosing that graph.

## Construction and bounds

Use \(L\) disjoint blocks of exactly \(b\) coordinates. Their majority values partition the vertices into \(2^L\) cells of the same size \(2^{n-L}\). Any unused coordinates are free within each cell. Choose an independent uniform cube isometry for every cell and put its copy of \(H\) on the internal edges of that cell. Delete every edge between cells. A full square in \(G\) would be connected inside one cell and would pull back to a full square in \(H\).

For the ideal observation at \(x,I\), read the whole face in the copy assigned to the cell of \(x\), even if part of the face crosses its boundary. Its expected law is \(M_H\) at every fixed \(x,I\): a uniform isometry takes the anchored tuple to a uniform vertex and uniform ordered distinct axes. Fix any affine \(A\), ordered \(I\) and event in the \(N_k\)-element pattern space. The contributions of different cells to the proportion of ideal observations in the event are independent. The range length in cell \(C\) is at most \(w_C=|A\cap C|/|A|\), with \(\sum_C w_C=1\) and \(\max_C w_C\le 2^{d-L}\). Hoeffding's inequality bounds the two-sided failure probability at tolerance \(t\) by \(2\exp(-2t^2 2^{L-d})\). There are at most \((d+1)2^{(n+1)d}\) nonempty affine subspaces of codimension at most \(d\), by describing each with at most \(d\) equations. There are at most \(n^k\) tuples and \(2^{N_k}\) events. The union bound leaves failure probability at most \(1/2\). Fix a choice satisfying all ideal total-variation estimates.

Changing from the ideal to the actual pattern costs at most the probability that the face meets more than one cell. Only the at most \(k\) blocks containing its free axes can change. In any such block the weight at \(x\) must be within \(k\) of half the block size. Under the uniform cube law this event has probability at most \((2k+1)c_b\). Under uniform \(x\in A\), choose pivot coordinates for its affine system. All the other coordinates are independent fair bits. If there are \(a\le d\) pivots in the block, its \(b-a\) free ones have a binomial weight, and the remaining contribution belongs to \([0,a]\) regardless of any dependence on the free bits. The free weight must lie in an interval containing at most \(2k+a+1\) integers. The maximal binomial atom \(c_j\) decreases in \(j\), yielding the bound \((2k+d+1)c_{\max(0,b-d)}\). A union bound over the affected blocks proves the first conclusion. For an average over all cosets, the mean boundary probability equals the ordinary cube probability for that same tuple, regardless of the measurement. Restricting the base to a space of mass \(2^{-s}\) costs at most \(2^s\) times the ambient probability. This proves the second conclusion. The asymptotic rates follow from \(c_j=O((j+1)^{-1/2})\).


### A sharper bound for a single adversarial fiber

For any odd \(M\ge3\), the first conclusion also holds with \(\eta_d\) replaced by
\[
 k(2k+1)\left(\frac1M+
  2^d\cos\!\left(\frac{\pi}{2M}\right)^b\right).
\]
The projection of a uniform affine flat to a block is uniform on an affine flat of the \(b\)-cube with codimension at most \(d\). For \(1\le j<M\), expand \(\exp(2\pi i j|x|/M)\) in Walsh characters. The absolute value of each coefficient is a product of \(b\) factors of magnitude \(|\cos(\pi j/M)|\) or \(|\sin(\pi j/M)|\). Oddness of \(M\) bounds each factor by \(\cos(\pi/(2M))\). Averaging over the flat keeps only characters in its annihilator, at most \(2^d\) terms. The roots-of-unity filter now bounds the probability of any single weight residue by \(1/M+2^d\cos(\pi/(2M))^b\). The majority boundary occupies at most \(2k+1\) weight values. Since \(\cos(\pi/(2M))^b\le\exp(-\pi^2 b/(8M^2))\), if \(d=o(b)\) one can take odd \(M\to\infty\) sufficiently slowly that the entire error tends to zero. With the specified \(L\) this holds for \(d=o(\sqrt n)\).

The codimension scale matters for these majority cells. On one block, impose the \((b-1)/2\) independent affine equations requiring the two bits of each of \((b-1)/2\) disjoint pairs to be complementary. The majority then equals the one unpaired bit. Every edge in its direction crosses a cell boundary at every vertex of this flat and is deleted. For a source of positive density this precludes a vanishing worst-fiber error on that flat. It places no restriction on constructions using a different partition.


### A concentration bound with the sharp codimension scale

Let \(X\) be uniform on any affine subspace of the \(b\)-cube with codimension \(d'\le d\), and write \(s=b-2d\). If \(s>0\), its Hamming weight \(W=|X|\) satisfies, for every real \(t\),
\[
 |\mathbb E e^{itW}| \le
 \max\{|\cos(t/2)|,|\sin(t/2)|\}^{s}.
\]
Choose an information set of \(r=b-d'\) coordinates, whose values form a uniform vector \(Y\) of independent bits. The other \(d'\) coordinates are affine forms in \(Y\). The exponential of \(it\) times their weight is a unit-modulus function \(g(Y)\) whose Walsh expansion is supported in the span \(V\) of their linear parts. In particular \(\dim V\le d'\). Write \(F(Y)=e^{it|Y|}\). Cauchy–Schwarz and Parseval give
\[
 |\mathbb E F(Y)g(Y)|^2 \le \sum_{S\in V}|\widehat F(S)|^2 .
\]
By independence of the bits, the right side is the probability that a vector \(Z\) of \(r\) independent Bernoulli \(\sin^2(t/2)\) bits lies in \(V\). On fixing the information coordinates of \(V\), its remaining \(r-\dim V\ge s\) bits have prescribed values if \(Z\in V\). Each one hits its value with probability at most \(\max\{\sin^2(t/2),\cos^2(t/2)\}\). This proves the assertion, also at the degenerate frequencies.

Fourier inversion on the circle bounds any atom of \(W\) by the mean of the right-hand side. It is at most \(\sqrt{8/(\pi s)}\) because the mean equals \(4\pi^{-1}\int_0^{\pi/4}\cos^s(t)\,dt\) and \(\cos t\le e^{-t^2/2}\) there. An integer version is \(2c_{2\lfloor s/2\rfloor}\), obtained by bounding the integrand on the circle by the sum of the two even powers of sine and cosine. For \(d\) disjoint complementary pairs with \(b-2d\) free bits, the weight has an atom of mass \(c_{b-2d}\). Thus the order \(1/\sqrt{b-2d}\) is attained.

In the majority construction one may take \(\eta_d=k(2k+1)\sqrt{8/(\pi(b-2d))}\) whenever \(b>2d\). In particular all the individual-fiber estimates hold simultaneously whenever \(L=d+\lceil4\log_2 n\rceil\) and \(b-2d\to\infty\). This includes \(d=\lfloor c\sqrt n\rfloor\) for every fixed \(0<c<1/\sqrt2\). For \(c>1/\sqrt2\) the allowance eventually includes the complementary-pair flat on one block exhibited above, where every edge in its unpaired direction is deleted. This sharp threshold concerns the majority-cell construction and the worst individual fiber.

### Uniformity on every affine subspace of codimension below half the dimension

Change the cell partition and fix \(0<\epsilon<1/2\). For every square-free \(H\subseteq Q_n\) and every fixed \(k\), there is a square-free graph \(G\) for which the rooted \(k\)-face pattern law differs from \(M_H\) by \(o_\epsilon(1)\), uniformly over every ordered \(k\)-tuple and **every individual affine subspace of codimension \(d\le(1/2-\epsilon)n\)**. In particular \(p(G)=p(H)+o_\epsilon(1)\). This strengthens the previous individual-fiber estimate; it uses five cyclic measurements whose coordinate sets overlap. Here and below \(k\) is held fixed in the error terms.

Choose a fixed odd prime \(q>8/\epsilon\). Assign labels \(u_i\in\{0,\ldots,q-1\}\) to the axes as equally as possible. Put \(a(u)=(1,u,u^2,u^3,u^4)\) with integer coefficients. Take \(M=q^h\) to be the largest power of \(q\) at most \(n^{12/25}\); thus \(n^{12/25}/q<M\le n^{12/25}\). For \(x\in Q_n\) form the five residues
\[
 Y(x)=\sum_{i=1}^n x_i a(u_i)\pmod M .
\]

For any nonzero frequency \(\xi\in(\mathbb Z/M)^5\), divide an integer representative of its entries by their largest common power of \(q\) strictly below \(M\). The resulting five coefficients yield a nonzero polynomial of degree at most four modulo \(q\). At most four of the \(q\) labels are roots. Thus the phase coefficient \(c_i=\xi\cdot a(u_i)\) is nonzero modulo \(M\) at all but at most \(4\lceil n/q\rceil\) coordinates.

Let \(X\) be uniform on a specified affine flat of codimension \(d\). Choose an information set of \(n-d\) free coordinates as in the preceding proof. The exponential phase from the other coordinates has Walsh support in a subspace of dimension at most \(d\), because their bits are affine forms of the free coordinates; the coefficients \(c_i\) are arbitrary here. Cauchy–Schwarz again bounds the squared correlation by the probability that independent bits of respective probabilities \(\sin^2(\pi c_i/M)\) land in this Walsh subspace. After conditioning on its information coordinates, at most \(2d\) of the original coordinates have been removed from the product estimate. At least \(n-2d-4\lceil n/q\rceil\ge\epsilon n\) retained factors, for sufficiently large \(n\), have \(c_i\not\equiv0\pmod M\). Oddness of \(M\) gives the bound
\[
 \bigl|\mathbb E\exp(2\pi i\,\xi\cdot Y(X)/M)\bigr|
 \le \cos(\pi/(2M))^{\epsilon n}
 \le \exp(-\pi^2\epsilon n/(8M^2)).
\]
Fourier inversion on \((\mathbb Z/M)^5\) therefore bounds the difference of **each individual point mass** from \(M^{-5}\) by \(\gamma=\exp(-\pi^2\epsilon n/(8M^2))\). The total variation from uniform is at most \(M^5\gamma/2=o(n^{-C})\) for every fixed \(C\), simultaneously for all those affine flats.

Partition the cyclic residues into consecutive bins of width \(w=\lfloor n^{3/100}\rfloor\) with one possibly shorter final bin. Five bin labels specify a cell. Under every allowed flat its weight is at most \((w/M)^5+M^5\gamma=O_\epsilon(n^{-9/4})\). For any fixed tagged face, each residue changes by cyclic distance at most \(kq^4\) from its value at the root. A crossing implies that some one of the five root residues is within \(kq^4\) of a bin boundary. Uniform cyclic residues have probability \(O_{k,q}(1/w)\) of that event; add \(M^5\gamma\) for the actual joint law on the flat. Thus the crossing probability is \(o(1)\) uniformly on individual flats.

Assign independent uniform isometries of \(H\) to the cells and keep their internal edges. For any fixed flat, tuple and event the independent cell range lengths have total squared length at most \(O_\epsilon(n^{-9/4})\). Hoeffding at tolerance \(n^{-1/16}\) has exponent \(\Omega_\epsilon(n^{17/8})\), which dominates the \(O(n^2)\) logarithm of the number of flats, tuples and events. The simultaneous ideal estimate and the crossing bound prove the claim. The ranks and flats can be selected after seeing \(G\). The parameter \(\epsilon\) is fixed before making the graph. By choosing the parameters on successive ranges of dimensions, an allowance \((1/2-o(1))n\) is also possible for **some** rate tending to zero.

For a near-optimal source sequence with limiting density above \(1/2\), every sketch in this linear rank range thus has all parallel-pair conditional means uniformly near the same positive \(m(H)\). Measurements on the even shore cost one extra ambient equation. The penalized-maximizer argument below transfers the averaged opposite-pair products to saturated and variationally near-optimal graphs. Its edit estimate is over the cube, so this last transfer yields the averaged conclusion only.

## Consequence for the cofinal obstruction

Write \(p(H)\) for the edge density and \(m(H)=\mathbb E_{x,i\ne j} f_i(x)f_i(x+e_j)\), where \(f_i\) indicates a retained edge. This is the probability of an occupied specified parallel pair in the labelled square law. It is at least \((2p(H)-1)_+\) by applying the two-event union bound to each pair and then averaging. The parallel-pair indicator is invariant under a flip of axis \(i\), so its mean on either shore equals its full-cube mean.

Apply the theorem with \(k=2\), using a single edge as an event in the same square law. The resulting graphs have \(p(G)=p(H)+o(1)\). On the even shore \(E\), write \(A_{ij}(u)\) for the conditional mean of \(G\)'s parallel-pair indicator given any linear measurement \(\sigma(x)=u\) of rank at most \(d-1\). Its fibers have ambient codimension at most \(d\) and partition a space of mass \(1/2\). Therefore
\[
 \max_{i\ne j}\mathbb E_u |A_{ij}(u)-m(H)|\le t+2\eta,\qquad
 \left|\mathbb E_{i\ne j,u} A_{ij}(u) A_{ji}(u)-m(H)^2\right|
 \le 2(t+2\eta).
\]
Both estimates hold uniformly in \(\sigma\), even if the measurement is chosen after seeing \(G\). The second also holds under any probability law on the ordered distinct pair, independent of \(u\). If the limiting optimal density exceeds \(1/2\), there are thus near-maximizers on which **every** such residual stays positive, for every prescribed sublinear rank allowance. Equalizing local pattern laws can enforce this positive value. The question whether *some* near-maximizing sequence has vanishing residual remains open. For each fixed tagged event its conditional mean has vanishing squared variation over the outputs of every such map, since the observations are bounded.

The averaged-fiber conclusion also admits pointwise degree control. Use blocks of size \(3^h\le n/L\), as large as possible, and let each of their balanced labels be the recursive majority of three. Its single-coordinate change probability is \(2^{-h}\), and at any input at most \(2^h\) coordinates change its value. Both facts follow inductively from majority of three. The same cell-weight argument applies and the ordinary boundary probability is at most \(k2^{k-1}2^{-h}\), by the edges of the rooted face. At each vertex, at most \(L2^h\le n(2/3)^h\) incident edges are deleted from its local isometric copy. Thus any normalized degree bounds for \(H\) persist up to \(o(1)\) when \(d=o(n)\). The majority-of-all-bits construction above gives the separate worst-fiber estimate.


### Exchange optimality at every scale

Let \(P_n\) be the exact optimal square-free edge density, choose the source \(H\) attaining \(P_n\), and set \(\gamma_n=P_n-p(G)=o(1)\) for the construction above. Let \(D(F,J)\) be the number of host edges in the symmetric difference divided by the total number of host edges. Given \(0<\lambda<1\), choose a square-free \(F\) maximizing \(p(F)-\lambda D(F,G)\). Comparing against \(G\), and then against an arbitrary square-free \(J\), gives
\[
 p(F)\ge p(G),\qquad D(F,G)\le\gamma_n/\lambda,\qquad
 p(J)-p(F)\le\lambda D(J,F).
\]
The third bound uses \(D(J,G)\le D(J,F)+D(F,G)\). In particular \(F\) is saturated, since a single addition has unit gain per edit. If an exchange deletes at most \(K\) edges and gains a positive integer \(a\) of edges, its edit count is at most \(2K+a\). Hence \(a\le\lambda(2K+a)\), which excludes every such exchange when \(2\lambda K<1-\lambda\). The same inequality controls the gain per edit for exchanges of arbitrary size.

Choose \(\lambda_n\to0\) with \(\gamma_n/\lambda_n\to0\), for example \(\sqrt{\gamma_n}+n^{-1/2}\) for large \(n\). For a fixed axis \(i\) write \(\Delta_i\) for the fraction of its edges differing in \(F\) and \(G\). At a uniform even root, the product of the two parallel \(i\)-edge indicators differs between \(F\) and \(G\) with probability at most \(2\Delta_i\), for any \(j\ne i\), by testing the two edges individually. Conditional means therefore differ in uniform fiber average by at most \(2\Delta_i\), under every measurement. Since all indicators are bounded by one and \(\mathbb E_i\Delta_i=D(F,G)\), changing \(G\) to \(F\) changes \(R_\sigma=\mathbb E_{i\ne j,u}A_{ij}A_{ji}\) by at most \(4D(F,G)\), simultaneously for every \(\sigma\). The same bound holds for any symmetric subprobability on ordered pairs with marginal weights at most \(1/n\), including the within-label sampling law in *shared_parity_sketches.md*. Thus the uniform-pair residual in \(F\) is still \(m(H)^2+o(1)\) for every allowed rank. Saturated near-maximizers obeying the displayed variational inequality, even with a growing forbidden exchange radius, need not have small residual under a hypothetical positive surplus. This argument does not assert that \(F\) attains \(P_n\).

## Tests of bounded description length

The same argument allows every test in a prescribed finite family \(\mathcal T_n\) of Boolean functions on the vertex. For an event of the rooted pattern and a test \(T\), average the ideal event indicator times \(T(x)\) over uniform \(x\). Its expectation is \(M_H(\mathrm{event})\mathbb E T\) and the cell range lengths sum to at most one, each at most \(2^{-L}\). If \(\log\log(3+|\mathcal T_n|)=o(n)\), one can choose \(L=o(n)\) with \(2^L/(\log(3+|\mathcal T_n|)+k\log n+N_k)\to\infty\). Hoeffding and the ordinary boundary bound then give vanishing absolute covariance with every test for every tagged pattern, uniformly. This includes all nonuniform Boolean circuits from a fixed finite bounded-fan-in basis with size at most a prescribed \(S_n=2^{o(n)}\), since their logarithmic count is \(O((S_n+1)\log(n+S_n+1))\). This is a probabilistic existence statement. It requires no circuit model for the original graph.

There is also a fixed-error exponential statement. Given \(\varepsilon>0\), take a fixed odd block size \(b\) sufficiently large that the single-edge crossing probability \(c_{b-1}\) is at most \(\varepsilon/16\), and take \(L=\lfloor n/b\rfloor\). Let \(0<c<1/(2b)\). Uniformly for all ordered single axes \(i\), all tests \(T\) computed by circuits of size at most \(2^{cn}\), and the all-one test, the ideal retained-edge correlation differs from \(p(H)\mathbb ET\) by \(o(1)\). Indeed the logarithmic number of tests is \(O(n2^{cn})=o(2^L)\). The crossing probability is exactly \(c_{b-1}\) on each used axis, since the other bits in its block must tie, and zero on unused axes. Thus \(p(G)\ge p(H)-\varepsilon\), and each row \(f_i\) of \(G\) has covariance with every such test of magnitude at most \(2c_{b-1}+o(1)\). A Boolean prediction \(T\) has success probability \(1-p_i+(2p_i-1)\mathbb ET+2\operatorname{Cov}(f_i,T)\), where \(p_i=\mathbb E f_i\). Its success is at most \(\max(p_i,1-p_i)+\varepsilon\) for large \(n\). With an exactly maximizing source, \(1/2\le p(H)\le3/4\) by the parity construction and the square-free face bound. Hence uniformly small fixed tolerances yield near-optimal graphs each of whose rows stays a positive Hamming distance from every circuit of size \(2^{cn}\). The exponent depends on the chosen tolerance.

The companion finite replay checks affine marginals for an explicit cell partition, the binomial boundary bounds, the variances of independently assigned ideal cell copies, and the resulting square-free gluing directly. It also checks the finite penalized-maximizer inequalities, absence of small improving exchanges and the residual edit bound against every square-free three-cube graph.

### Logarithmically growing tagged faces on all allowed affine fibers

Fix \(0<\varepsilon<1/2\) and \(0<a<1/3\). For every square-free \(H_n\subseteq Q_n\), there is a square-free \(G_n\subseteq Q_n\) such that, simultaneously for all \(1\le k\le\lfloor a\log_2 n\rfloor\), all ordered \(k\)-tuples \(I\), and all nonempty affine flats of codimension at most \((1/2-\varepsilon)n\), the total-variation distance from the full labelled \(k\)-face law of \(H_n\) tends to zero. The source law averages over the vertex and ordered directions. The conclusion takes the supremum over the named flats and tuples. It preserves the source edge density up to \(o(1)\).

Choose real exponents
\[
 a<\alpha<\gamma<\beta,\qquad \alpha+2\beta<1.
\]
Such a choice is possible because \(3a<1\). Let \(\ell=\lfloor n^\alpha\rfloor\), and fix an odd prime \(q>2/\varepsilon\). Choose columns \(c_i\in\mathbb F_q^\ell\), \(1\le i\le n\), such that the first entry in every column is one and for every nonzero \(u\in\mathbb F_q^\ell\),
\[
       \#\{i:u\cdot c_i=0\}\le\varepsilon n.
\]
To see existence choose the other entries independently uniformly. If only the first component of \(u\) is nonzero the count is zero. For every other nonzero \(u\), the zero count has law \(\mathrm{Bin}(n,1/q)\). Its probability of exceeding \(\varepsilon n\) is at most \(\exp(-2n(\varepsilon-1/q)^2)\). There are \(q^\ell=\exp(o(n))\) vectors to test. Fix such columns and lift their entries to the integers \(0,\ldots,q-1\).

Take \(M=q^{\lfloor\beta\log_q n\rfloor}\), \(w=\lfloor n^\gamma\rfloor\). The address at a vertex \(x\) first records the vector of residues \(\sum_i x_i c_i\bmod M\). Divide each cyclic coordinate into consecutive bins of size at most \(w\), taking \(\lceil M/w\rceil\) bins with a possibly shorter last bin. The cell is the resulting tuple of \(\ell\) bins.

For any nonzero frequency of \((\mathbb Z/M)^\ell\), divide its integer representative vector by its largest common power of \(q\) dividing \(M\). The reduction modulo \(q\) is nonzero. Wherever its dot product with \(c_i\) is nonzero modulo \(q\), the original frequency on that bit is nonzero modulo \(M\). Thus there are at most \(\varepsilon n\) zero-frequency coordinates. On a flat of codimension \(d\le(1/2-\varepsilon)n\), writing \(n-d\) free bits in systematic form and removing the at most \(d\) further information coordinates of the determined-bit phase leaves at least \(\varepsilon n\) nonzero frequencies. The systematic Parseval estimate therefore bounds every nontrivial characteristic function by
\[
     \cos(\pi/(2M))^{\varepsilon n}
       \le \exp(-c_\varepsilon n/M^2).
\]
This applies to every allowed affine offset. Fourier inversion on the finite abelian group gives pointwise relative error at most \(M^\ell\exp(-c_\varepsilon n/M^2)=o(1)\) from the uniform residue law. Indeed \(\ell\log M=O(n^\alpha\log n)\), whereas \(n/M^2\ge n^{1-2\beta}\).

It follows that the conditional mass of each cell on each flat is at most
\[
       (1+o(1))(w/M)^\ell=\exp(-\Omega(n^\alpha\log n)).
\]
Changing up to \(k\) bits changes each integer address by at most \(k(q-1)\) in cyclic distance. To cross a bin boundary, at least one of the \(\ell\) residues must lie within this distance of a boundary. The fraction of residues at risk in one coordinate is at most \(\lceil M/w\rceil(2k(q-1)+1)/M\). Hence for \(k\le a\log_2 n\) the chance that the face meets a cell boundary is \(O_q(\ell k/w)=o(1)\), uniformly on every allowed flat. This estimate treats all \(2^k\) corners at once.

Place independent uniform isometric copies of \(H_n\) inside the cells as before. The logarithm of the number of test events for a \(k\)-face is \((\log 2)\,2^{k2^{k-1}}=\exp(O_a(n^a\log n))\). The logarithm for all flat and axis choices adds only \(O(n^2+k\log n)\), and there are \(O(\log n)\) values of \(k\). For each test Hoeffding's exponent at tolerance \(1/n\) is at least \(2n^{-2}\exp(\Omega(n^\alpha\log n))\). Since \(a<\alpha\), the union bound gives one choice meeting all ideal tests. Adding the uniform crossing error proves the assertion. All exponents and the code alphabet are fixed before constructing the graph. The cube map repeats the local law of a prescribed source; it supplies no unrestricted extremal-density upper bound.

### An obstruction at half the ambient rank for this partition

The first address coordinate in both modular constructions is \(|x|\bmod M\). Fix a marked axis \(j\) and reserve it plus \(M\) other coordinates; reserve at most one further coordinate to leave the remaining count even. Impose one affine equation on each remaining disjoint pair making its bits complementary. Fix \(x_j=0\) and the extra bit, if any. The pairs contribute a fixed integer to \(|x|\). By fixing the \(M\) other reserved coordinates to a suitable Hamming weight from \(0\) to \(M-1\), arrange that the total weight is the last residue of a bin. There are at least two bins for large \(n\). All \(j\)-edges from this affine flat cross the first-coordinate boundary and are deleted, regardless of the isometric copies. Its codimension is \(n/2+O(M)=n/2+o(n)\). For any source of positive limiting density its single-edge event therefore fails the claimed worst-flat uniformity on this flat. This construction-specific obstruction explains the half-rank scale and leaves other partitions open.
