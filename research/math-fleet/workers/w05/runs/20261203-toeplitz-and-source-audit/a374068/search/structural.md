# The exchange lemma and the global weight ordering

Let \(P_m(d)\) be the permanent of the symmetric matrix with zero diagonal and entries \(d_{|i-j|}\) elsewhere. The question here distinguishes two assertions. The first moves the smallest remaining weight directly to the end of an already sorted prefix. The second compares every arrangement to the globally increasing arrangement.

## The proposed exchange fails for unrestricted weights

At matrix order five, \(d=(1,0,1,0)\) allows precisely the odd distances. The two vertex parities have sizes three and two, so no permutation can use only allowed entries. The permanent is zero. After the first two weights are exchanged, the allowed distances are two and three, giving a simple five-cycle. Its two oriented cycles are precisely the allowable permutations, giving permanent two.

The failure persists for distinct strictly positive weights. With \(d=(10,1,11,2)\), moving the minimum directly to the front changes the permanent from \(365406\) to \(396816\). It even persists for distinct prime weights \(d=(17,2,19,3)\), where the change is \(5490276\) to \(6034296\). These four primes are not the first four. None of these arrangements is a counterexample to the registered global conjecture. Directly expanding the \(5!\) permutations verifies the integers.

## A coefficientwise theorem for small orders

Put \(w_j=x_1+\cdots+x_j\) for \(x_i\ge0\). For every \(m\le7\) and every permutation \(\sigma\) of the \(m-1\) weights, every coefficient in
\[
 P_m(w_{\sigma(1)},\ldots,w_{\sigma(m-1)})-P_m(w_1,\ldots,w_{m-1})
\]
is a nonnegative integer. Hence increasing order minimizes the permanent for all nonnegative weights in these orders, allowing equalities and zero weights.

The finite proof in [gap_coefficients.py](gap_coefficients.py) enumerates derangements, groups their equal monomials according to their distance-count vectors, and expands every monomial exactly in the integer polynomial ring. It suffices to test the exponents occurring in the canonical polynomial since each competitor separately has nonnegative coefficients. The results in [orders 3–6](gap_coefficients.log) and [order 7](gap7.log) cover 872 arrangements in those five orders. Orders at most two have only one arrangement.

A coefficient has a direct interpretation. Color each edge of a derangement with an integer from one through the rank of the weight on that edge. For exponent vector \(\alpha\), its coefficient counts colored derangements with exactly \(\alpha_i\) edges of each color \(i\). A proof of the displayed inequality for every order via these coefficients would establish the unrestricted global conjecture.

## A restriction on a combinatorial injection

A single productwise injection comparing the *uncolored* derangements cannot establish even the order-four case. Take the alternative distance ranks \((1,3,2)\). Consider the increasing event that a derangement either uses some rank three or uses rank at least two on two or more edges. Of the nine derangements, eight satisfy this event for the sorted ranks but only six for the alternative ranks. For the sorted ranks its complement consists solely of \((12)(34)\). For the alternative it also contains the two orientations of the boundary four-cycle, each with distance multiset \(1,1,1,3\) and rank multiset \(1,1,1,2\). Thus no bijection can always dominate the ordered list of individual edge ranks. The obstruction allows injections that depend on a chosen gap monomial.

## All orders for weights in a given interval

Let \(m\ge3\), and suppose all weights lie in \([a,b]\) with \(a>0\) and
\[
 (b/a)^{m-1}\le\frac{m-1}{m-2}.
\]
Then sorting any adjacent inversion does not increase \(P_m\). In particular the increasing arrangement is a global minimum.

Write \(D_m\) for the number of derangements of \(m\) labels. Every ordered pair \(i\ne j\) occurs as an edge in exactly \(D_m/(m-1)\) derangements, by symmetry. Differentiating the permanent with respect to \(d_k\) gives a sum of exactly \(c_k=2(m-k)D_m/(m-1)\) nonnegative monomials, each of degree \(m-1\), counted with multiplicity. Throughout the box,
\[
 c_k a^{m-1}\le\partial_{d_k}P_m\le c_k b^{m-1}.
\]
Since \(c_k/c_{k+1}\ge(m-1)/(m-2)\), the partial derivatives are nonincreasing with distance at every point of the box. Swapping an adjacent inversion transfers weight from \(k\) to \(k+1\) along a straight segment inside the box, whose directional derivative is nonpositive. Repeated swaps prove the assertion. The prime ranges in the registered conjecture generally exceed this interval condition.

Two other all-order families permit a direct inclusion argument with arbitrary spread. If a single weight is smaller and all others equal, the graph of positions at that distance is a disjoint union of paths. Concatenate these paths into one path after a vertex relabeling. The canonical distance-one class then contains all the smaller-weight edges of the other arrangement. The canonical matrix is entrywise smaller in this labeling. If a single weight is larger and all others equal, the canonical largest-distance class consists of one unordered edge. It embeds into any competing nonempty distance class. Entrywise monotonicity of the permanent proves global minimality in both families.

## Prime-specific exchange

The positive-prime example above uses \(17,2,19,3\). For the *first* \(m-1\) primes the direct-prefix lemma remains open. A targeted calculation in [structured.cpp](structured.cpp) places the smallest prime at distance two, begins from parity-separated assignments suggested by the obstruction, and decreases the exact ratio of the two permanents under the remaining swaps. In matrix orders 11–18 this produced no failed exchange. This is a bounded diagnostic only. The all-order registered statement remains unresolved.

## The first-order colored coefficients in every order

For row index \(i\in\{0,\ldots,m-1\}\), the multiplicity of distance \(d\) in that row is
\[
 t_i(d)=\mathbf1_{\{d\le i\}}+\mathbf1_{\{d\le m-1-i\}} .
\]
It decreases weakly in \(d\). The ordinary rearrangement inequality therefore shows that, for every nondecreasing function \(\phi\), the increasing assignment minimizes \(\sum_{j\ne i}\phi(d_{|i-j|})\) in *each individual row*. In particular each row has the minimum possible number of entries exceeding any fixed threshold. This compares all independent single-row choices and does not address collisions between columns chosen by different rows.

It does prove the coefficients with exactly one high color for every order. Write \(S_r=\{d:\sigma(d)\ge r\}\) for the distance classes assigned a weight containing gap \(x_r\), with \(r>1\). The coefficient of \(x_1^{m-1}x_r\) is
\[
 \frac{2D_m}{m-1}\sum_{d\in S_r}(m-d).
\]
Indeed any eligible directed edge can receive color \(r\), and each lies in exactly \(D_m/(m-1)\) derangements. Among the fixed-size possible sets \(S_r\), the sum is minimized by the largest distances \(r,\ldots,m-1\). The unresolved coefficients involve at least two high colors.
