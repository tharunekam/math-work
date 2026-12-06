# A support obstruction and an exact countermodel for prime-exponent resets

Fix a fine target width \(H^{-t}\), \(0<t<\infty\). A finite tuple of distinct marked prime exponents \(B=(b_1,\ldots,b_k)\subset(0,t]\), with \(v=\min B\), is said here to satisfy the covering inequality if
\[
             s-\sum_{b\in B,\ b<s} b\ \le v\qquad (v\le s\le t).       \tag{1}
\]
Multiplicity counts in the sum. The two results below identify the reach of estimates obtained by smoothing an inserted prime tuple uniformly in the residual ordinate.

## Necessary support size

Choose fixed dyads \(c_iH^{b_i}\le p_i\le C_iH^{b_i}\) with fixed positive \(c_i,C_i\), and fixed positive coefficients on the increments \(w(p)=\log(p/(p-1))\). Give their sum any probability law on the allowed tuples, and convolve with any probability kernel supported within a fixed multiple of \(H^{-t}\). In coordinates rescaled by \(H^v\), for every \(v<s\le t\) the support is contained in a set of length
\[
  O\!\left(H^{v+\sum_{b_i<s}b_i-s}(\log H)^{-j}\right),\qquad
  j=\#\{i:b_i<s\}\ge1.                                                  \tag{2}
\]
Indeed the \(j\) earlier primes have at most \(O(H^{\sum_{b_i<s} b_i}/(\log H)^j)\) joint assignments by the elementary prime upper bound on fixed-factor intervals. The remaining jumps and the fine window lie in an interval of length \(O(H^{-s})\) per assignment. Rescale and add lengths. An additional bounded shift translates this same covering.

If any left-hand inequality in (1) fails, or is an equality at some \(s>v\), the support length tends to zero. The total variation distance from every probability law with uniformly bounded rescaled density consequently tends to one. This rules out even an \(L^1\) approximation of a positive normalized deterministic inverse kernel. For exponents drifting by \(o(1)\), strict failure still rules it out; at a limiting equality the subpower drift can exceed the logarithmic savings, so (2) only enforces the weak inequality (1) in this generality. For a whole narrow dyad at \(b_i=v\), the necessary cardinality condition is \(k+1>t/v\) at fixed powers, including the logarithmic loss at equality.

The actual derivative hypothesis controls the Euler law at one ordinate. It does not give a density bound uniformly on each of the numerous moving support intervals in (2). An estimate after averaging over the actual residual Euler law can therefore be stronger than a deterministic inverse-kernel approximation.

## A countermodel for every covered tuple simultaneously

Let \(\Pi\) be a Poisson process of intensity \(db/b\) on \((0,\infty)\). Write \(S(s-)=\sum_{b\in\Pi,b<s}b\) and let \(D_t=\max_{0<s\le t}(s-S(s-))\) with \(L_t\) its earliest maximizer. Almost surely \(0<D_t\le L_t\le t\) for all \(t\): the small dyadic sums \(S(q)/q\) form a stationary ergodic factor of the independent rescaled Poisson cells. They are at most \(1/2\) with positive probability (impose a void on \((q/4,q]\) and apply Markov to the smaller independent sum of mean \(q/4\)). Such dyadic scales occur arbitrarily near zero. The deficit tends to zero at zero, and away from zero has finitely many jumps with its value taken before the downward jump, so the positive maximum is attained. For any added tuple satisfying (1),
\[
 (D_t,L_t)(\Pi+B)=(D_v,L_v)(\Pi).                                      \tag{3}
\]
Until and including \(v\) the deficits are unchanged. Beyond \(v\), (1) bounds them by \(v-S(v-)\le D_v\). Using the earliest maximizer deals with ties.

Here is a scale-equivariant modification \(\Xi_t=T_t(\Pi)\). Put \(D=D_t,\ L=L_t\). Fix \(0<\eta<1/10\) and choose the first \(\epsilon=L2^{-j}<\min(D/100,\eta L/4,L/100)\), \(j\ge7\), with \(S(\epsilon)<L/100\) and \(\Pi([\epsilon,4\epsilon])=0\). Arbitrarily small empty annuli of ratio 64 occur almost surely by independence on disjoint annuli. Each sufficiently small such annulus contains a whole eligible \([\epsilon,4\epsilon]\), for every \(L>0\); the sum criterion follows by convergence at zero. The tests inspect only points below \(L/2\). Take \(\sigma=U\epsilon\) for one independent \(U\) uniform in \((1/12,1/10)\), common to all scales. Remove the points through \(\epsilon\). Put in the geometric mesh \(\sigma(2/3)^j,\ j\ge1\), of total weight \(2\sigma\). For the cluster put
\[
 W=D+S(\epsilon)-2\sigma,\qquad n=\left\lfloor W/(1.002\sigma)\right\rfloor .
\]
Since \(D/\sigma>1000\), \(1.002\sigma\le W/n<1.004\sigma\). Take \(n\) equally spaced distinct points from \(\sigma\) to \(2W/n-\sigma<1.008\sigma\), whose exact sum is \(W\). Thus the new mass through \(\epsilon\) is exactly \(D+S(\epsilon)\).

Write \(S_t^*(s-)\) for the prefix sum of \(\Xi_t\). Then
\[
 S_t^*(s-)\ge s\quad(0<s\le t),\qquad S_t^*(L-)=L,\qquad
 S_t^*(b-)>b\quad\hbox{at every newly added point }b.                   \tag{4}
\]
Above \(\epsilon\), the old sum increased by exactly \(D\). For the mesh, the sum strictly below each mesh point \(b\) is \(2b\), which also covers the adjacent gap. Below \(\sigma\) the whole mesh totals \(2\sigma\), covering the cluster's entire span; beyond the cluster its full mass exceeds \(\epsilon\). These observations prove (4). The weighted mass tends to zero at zero and \(S_t^*(t)\le S(t)+t\). Scale equivariance supplies uniform integrability and vanishing expectation for the normalized small-scale tail. Above \(\eta t\) the complete configuration is unchanged.

The endogenous finite tuples satisfying (1) in \(\Xi_t\) are exactly those in \(\Pi\), pathwise. An original tuple containing a removed point has minimum \(v\le\epsilon<D\). Its available total below \(L\) is at most \(S(L-)=L-D<L-v\), violating (1) at \(s=L\). A new tuple containing any added point has minimum \(v\le\epsilon<L\), itself an added point. By (4) its available total strictly below \(L\) is at most \(S_t^*(L-)-S_t^*(v-)<L-v\). It also violates (1). Remaining tuples use only unchanged points and their membership depends only on their positions. This works at every rank, including equality cases of (1).

With the same independent \(U\), equation (3) implies \(T_t(\Pi+B)=T_v(\Pi)+B\) whenever (1) holds: the data used to modify the small configuration lie below \(L_v/2<v\). For each rank \(k\) and every nonnegative measurable test \(F\) of an ordered tuple and its complete residual configuration, Mecke's formula and the endogenous equality therefore give the exact identity
\[
 \mathbb E\!\sum_{\substack{B\in\Xi_{t,\ne}^k\\(1)}}F(B,\Xi_t-B)
   =\int_{\substack{B\in(0,t]^k\\(1)}}
        \mathbb E[F(B,T_{\min B}(\Pi))]\prod_{i=1}^k\frac{db_i}{b_i}.
\]
The sum is over ordered distinct points at most \(t\); the integral disregards diagonals of product measure zero. The expression is valid jointly with arbitrary residual tests, including conditions on several upper bands and their voids. The same statement holds without \(T\) for the ordinary process, whose small weighted prefix need not obey (4).

Thus a cloud can satisfy every exponent-level Palm reset allowed by the deterministic kernel support bound while carrying the rational denominator floor at every scale, with no mass escaping through exponent zero. The construction uses real point positions and does not encode the prime mantissas, signed error numerators, or an Euler-product ordinate. Those extra data, or cancellation after integrating against the true residual law, can distinguish the arithmetic problem from this model.
