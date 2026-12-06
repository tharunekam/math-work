# Signed multiplicities of the parity outmap

Orient the retained edges of a spanning subgraph of \(Q_n\) from even to odd and all other edges from odd to even. Let \(O(x)\in\{0,1\}^n\) record which directions point out of \(x\). For each output pattern \(y\), set
\[
 a_y=\#\{x\text{ even}:O(x)=y\}-\#\{x\text{ odd}:O(x)=y\},\quad
 L=\max_y|a_y|,\quad \alpha=2^{-n}\sum_y|a_y|.
\]
If all the axes prescribed by \(y\) are reversed, \(a_y\) is the resulting excess of even over odd sinks. This interpretation uses the orientation alone. The estimates hold for every spanning cube subgraph.

Write \(m_i=2p_i-1\), where \(p_i\) is the fraction of \(i\)-edges retained. When \(\alpha=0\), all \(m_i=0\). For \(\alpha>0\) one has the finite bound
\[
 \sum_i \left[1-h_2\!\left(\frac{1+m_i/\alpha}{2}\right)\right]
 \le \log_2\frac{2L}{\alpha}.
\]
Here \(h_2\) is binary entropy in bits, with its usual values at the endpoints. In particular
\[
 \sum_i m_i^2\le 2\alpha^2\log(2L/\alpha),
\]
with natural logarithm in the latter formula. The entropy bound can be used directly for anisotropic direction means.

To prove it, put \(N=2^n\), \(A=N\alpha\). At every vertex the signed retention in direction \(i\) is \((-1)^{|x|}(2O_i(x)-1)\). Hence \(Nm_i=\sum_y a_y(2y_i-1)\). Fold a negative signed multiplicity at \(y\) to the antipodal output \(\bar y\). The resulting nonnegative integer counts are \(c_y=(a_y)_++(-a_{\bar y})_+\), have sum \(A\), and are individually at most \(2L\). For \(Y\) with probability law \(c_y/A\),
\[
 \mathbb E(2Y_i-1)=m_i/\alpha,\qquad
 H(Y)\ge\log_2(A/(2L)).
\]
Subadditivity of entropy also gives \(H(Y)\le\sum_i h_2((1+m_i/\alpha)/2)\). Combining these inequalities gives the first bound. For the second use \(1-h_2((1+s)/2)\ge s^2/(2\log 2)\); the corresponding natural-log divergence has second derivative \(1/(1-s^2)\ge1\) and vanishes with its first derivative at zero.

Consequently a sequence with \(\log(1+L)=o(n)\) has \(p=1/2+o(1)\). This allows exponentially large ordinary outmap fibers when their two shores largely cancel. Quantitatively, if \(p\ge1/2+\varepsilon\) and \(4\varepsilon^2 n\ge1\), some axis reversal has an excess of at least \(\frac12\exp(2\varepsilon^2 n)\) sinks on one shore. Indeed \(s=\sum_i m_i^2\ge4\varepsilon^2n\). The preceding bound gives \(\log L\ge s/(2\alpha^2)+\log(\alpha/2)\), whose right hand side is decreasing on \(0<\alpha\le1\) when \(s\ge1\). This gives a necessary multiplicity condition on a putative super-half sequence. The empty cube graph has \(L=2^{n-1}\), so square-freeness alone allows exponential values of \(L\) at low density.

## Exact extremum with at most one net sink per output

The unique-sink maximum remains exact in a larger class. For every real vector of prices \(w\), the maximum of \(\sum_i w_i m_i\) over all square-free cube subgraphs with \(L\le1\) is
\[
 2^{-n}\sum_y\left|\sum_i w_i(2y_i-1)\right|.
\]
Indeed the signed fiber identity bounds it by this expression whenever \(|a_y|\le1\). In the unique-sink class the outmap is bijective and \(|a_y|=1\) automatically. The verified weighted attainment theorem therefore supplies equality. The cyclic triples below demonstrate strict inclusion: they have repeated outmap values and \(L=0\). For uniform prices this proves the same all-dimensional exact edge maximum in both classes.

More generally sort the \(N\) numbers \(|\sum_i w_i(2y_i-1)|\) in decreasing order \(t_1,\ldots,t_N\). Fill slots of capacity \(L\) in that order until \(A\) units have been placed. The resulting sum of slot occupancy times \(t_j\), divided by \(N\), bounds \(\sum_i w_i m_i\). This follows by moving mass \(|a_y|\) from lower-valued to higher-valued slots. It uses the actual signed multiplicities and remains exact at \(L=1,A=N\).

## Mass on strongly imbalanced output patterns

One can also force a positive fraction of vertices onto patterns whose imbalance has the favorable sign. Put \(\mu=2p-1\), \(s(y)=\sum_i(2y_i-1)\), and let \(0<h<1\). For every threshold \(T\ge0\),
\[
 \frac1N\sum_{\substack{|a_y|>T\\ \operatorname{sgn}(a_y)s(y)\ge hn}} |a_y|
 \ge \frac{\mu-h\alpha}{1-h}
       -\frac{T}{N}\#\{y:|s(y)|\ge hn\}.
\]
Indeed the signed contribution of any pattern outside the alignment event is at most \(hn|a_y|\). The remaining contribution is at most \(n|a_y|\). Their signed sum is \(Nn\mu\), which forces aligned mass at least \((\mu-h\alpha)/(1-h)\). Discarding aligned patterns with multiplicity at most \(T\) costs at most the displayed binomial-tail term. Every unit of mass that remains represents at least one distinct vertex of the more numerous input shore.

The tail term is at most \(2T\exp(-nh^2/2)\): for a uniform pattern the exponential moment of \(s(y)\) is \((\cosh t)^n\le\exp(nt^2/2)\), and both signs have the same law. Thus if \(p\ge1/2+\varepsilon\), taking \(h=\varepsilon\) and \(T=\exp(n\varepsilon^2/4)\) forces aligned net mass at least \(\varepsilon/(1-\varepsilon)-2\exp(-n\varepsilon^2/4)\). Applied inside any coordinate face with high density, the same statement uses its local dimension, shores and direction patterns.

For an example, partition \(n=3k\) directions into cyclic triples and set \(O_i(x)=x_i\mathbin{\rm xor}x_{i+1}\) with the successor in its own triple. These outputs reverse in their own direction and hence define an orientation. Each nonempty outmap fiber permits an independent simultaneous bit flip on each triple, so every occupied output has \(2^k\) preimages. Complementing one triple changes the input shore, giving \(L=0\). In the associated graph the signed retention in row \(i\) depends on every bit except \(i\) and its successor. For any two distinct axes at least one of the two row flags therefore flips when crossing the other axis. No square can be full. Every directional density is exactly one half.

The replay also checks every ternary weight vector through dimension three, including attainment in the larger class \(L\le1\). It checks the exponentially scaled entropy inequality with exact integers for all 4,114 spanning graphs through dimension three and checks the cyclic-triple examples through dimension twelve. The separately formalized theorem for exact unique-sink maxima passed the pinned kernel in run 47607812101; the entropy inequality here is a mathematical argument with an independent finite replay.


## Missing output patterns at the exact bound

Let \(g(y)=\sum_i w_i(2y_i-1)\) and let \(D=\sum_y |g(y)|-\sum_y a_y g(y)\) be the unnormalized deficit. For \(L\le1\), every summand is nonnegative. An output omitted by the outmap contributes its full \(|g(y)|\). If \(M\) is the number of omitted patterns, then for every \(\tau>0\)
\[
 M\le \#\{y:|g(y)|<\tau\}+D/\tau.
\]
For generic weights (all \(g(y)\ne0\)), equality in the score bound therefore forces a bijective outmap, and \(a_y=\operatorname{sgn}g(y)\) for every output. More generally there are exactly \(M\) preimages beyond the first among occupied patterns, so at most \(2M\) input vertices have a repeated output. In odd dimension and at uniform prices, every \(|g(y)|\ge1\) and \(D=4(E_{\max}-|E(H)|)\). In particular each edge below this class's maximum costs room for at most four omitted outputs.

This bijectivity also restricts actual two-axis faces. For any two axes, let \(v_{ij},o_{ij},f_{ij}\) be the fractions of their faces empty, occupied by two opposite edges, and full, respectively. At each corner the product of the two signed outmap bits equals the product of the two signed edge-retention flags. Averaging the four corner products gives \(+1\) for an empty or full square, \(-1\) for two opposite edges, and zero otherwise. It follows that \(v_{ij}-o_{ij}+f_{ij}\) equals the corresponding second moment of the output law. That law has total variation distance exactly \(M/2^n\) from uniform, by counting the omitted outputs. Hence
\[
 |v_{ij}-o_{ij}+f_{ij}|\le 2M/2^n.
\]
In particular, for graphs in which all faces have 0, 1 or 3 edges, a generic-price exact maximizer under \(L\le1\) has no empty face. A near-maximizer in that class has every directional vacancy at most \(2M/2^n\). These conclusions concern the global outmap. Bijectivity on individual proper faces is a separate condition.


## Joint law of retained directions on the two shores

Write \(Y(x)=2O(x)-1\), \(\sigma(x)=(-1)^{|x|}\) and \(R(x)=\sigma(x)Y(x)\). Here \(R_i=+1\) precisely when the incident \(i\)-edge is retained. Take \(g(y)=w\cdot y\) on sign vectors and choose \(\eta(y)=\operatorname{sgn}g(y)\), with any prescribed sign at ties. The reference law is the law of
\[
 \bigl(\eta(y),\,\eta(y)y\bigr)
\]
for uniform \(y\in\{-1,1\}^n\). If \(P\) is the actual law of \((\sigma(x),R(x))\) for uniform \(x\), and \(P_w\) is this reference, then for \(L\le1\) and every \(\tau>0\),
\[
 d_{\rm TV}(P,P_w)
 \le 2^{-n}\left(\#\{y:|g(y)|<\tau\}+D/\tau\right).
\]
Indeed the reference has one copy of a distinct joint outcome for each \(y\), since \((s,r)\) recovers \(y=sr\). The actual law shares that copy exactly when the fiber of \(y\) has at least one input with the prescribed sign. Thus \(2^n d_{\rm TV}\) equals the number of unrepresented prescribed outcomes. At each such \(y\), one has \(a_y g(y)\le0\). The deficit there is at least \(|g(y)|\); all other deficits are nonnegative by the unit-fiber bound. This proves the estimate for all real weights, including ties.

Suppose all \(g(y)\ne0\) and equality is attained in the weighted score. Every output is represented exactly once and has its prescribed input shore. Antipodal signs \(y,-y\) therefore give the same retained pattern \(r\), with \(w\cdot r>0\), on opposite input shores. **Each retained pattern in the positive halfspace occurs at exactly one vertex of each shore; no other pattern occurs.** This determines the entire law of the incident retained directions on each shore. In particular,
\[
 m_i=2^{-n}\sum_y \operatorname{sgn}(w\cdot y)y_i
\]
for every maximizing graph and every axis \(i\).

At uniform prices in odd dimension \(n=2k+1\), the positive patterns are exactly the subsets with more than \(n/2\) retained directions. Each shore thus has exactly \(\binom nd\) vertices of degree \(d\) when \(d>n/2\), and none at smaller degrees. Across both shores the degree law is that of \(\max(Z,n-Z)\) for \(Z\sim{\rm Bin}(n,1/2)\). The difference between the two conditional sums with \(y_i=1,-1\) is nonzero exactly when the other \(2k\) signs sum to zero. Consequently every directional signed retention is \(\binom{2k}k/2^{2k}\). At an integer edge deficit \(e\) from the maximum, the joint law is within \(4e/2^n\) in total variation, by taking \(\tau=1\) and using \(D=4e\). This identifies the direction and degree statistics of the unit signed-fiber class's maximizers without requiring their proper-face outmaps to be bijections.
