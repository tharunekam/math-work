# A universal bound for split-prime agreement-code certificates

Status: ordinary proof. This is a bound on the guaranteed multiplicity **certificate** for a particular CM construction method. It does not lower-bound an arbitrary actual planar distance palette, and is not a proof of Erdos661.

## 1. Result and scope

Let \(F\) be totally real of degree \(d\), and \(K/F\) be quadratic CM. Choose any finite set of distinct primes \(\mathfrak p_i\) of \(F\), split in \(K\), with residue sizes \(q_i=N\mathfrak p_i\). At each \(\mathfrak p_i\), the two residues of a point in \(K\) are symbols in two alphabets of size \(q_i\). Let
\[
X=\prod_i [q_i]^2,\qquad N=|X|=\prod_i q_i^2.
\]
For \(x,y\in X\), write \(e_i(x,y)\in\{0,1,2\}\) for the number of equal symbols in the two coordinates of prime \(i\), and set
\[
W(x,y)=\prod_i(1+e_i(x,y)).
\]
For **arbitrary** nonempty codes \(C_A,C_B\subseteq X\), including unequal and cross-prime-correlated codes, define
\[
L=\min_{x\in C_A,y\in C_B} W(x,y),\qquad
G=L\frac{\sqrt{|C_A||C_B|}}{N}.
\]
If \(r_2\) chosen prime ideals have absolute norm \(2\), then
\[
\boxed{G\le(25/16)^{r_2}\le(25/16)^d.}
\]
Every prime of residue size at least \(3\) has normalized factor at most **one**. For a balanced construction the actual lesser of the two residue densities is no larger than their geometric mean, so optimizing asymmetric codes cannot evade this bound.

Allow arbitrary positive finite valuation depth \(k_i\) at each selected prime, replacing the two symbols by local residues modulo the \(k_i\)-th power and replacing \(e_i\) by the sum of the two truncated valuations of a difference. With the corresponding ambient cardinality \(N=\prod_i q_i^{2k_i}\), the analogous bound is
\[
\boxed{G\le\prod_{i:q_i=2}\left(3-2^{1-k_i}\right)\le3^{r_2}\le3^d.}
\]
At a binary prime with \(k_i=1\), one can substitute the stronger \(25/16\) from the first result. These are sufficient upper bounds; no optimality of the binary two-symbol block constants is asserted.

Consequently the code-density times guaranteed-allocation factor in this model cannot by itself pay the \(4^d\) volume increase from a product of complex disks to its doubled difference window. The one-layer ratio is at most \((25/64)^d\); the arbitrary-depth ratio is at most \((3/4)^d\). The conclusions hold regardless of the number of selected primes of larger norm.

## 2. Exact scalar weighted maximum inequality

On an alphabet of size \(q\ge2\), set
\[
H(i,j)=2^{\mathbf1_{i=j}},\qquad
C_q=\max\{q,(q+3)/2\}.
\]
For any nonnegative vectors \(f,g\),
\[
\|f\|_2\|g\|_2
\le C_q\max_{i,j}\frac{f_i g_j}{H(i,j)}. \tag{1}
\]
If either vector vanishes this is immediate. Otherwise normalize the maximum on the right to one by dividing one vector by that maximum. Write \(a=\max f\), \(b=\max g\), \(t=ab\). When \(t\le1\), \(\|f\|_2\|g\|_2\le qt\le q\).

Suppose \(t>1\). A maximizing coordinate of \(f\) and a maximizing coordinate of \(g\) must coincide, because every off-diagonal product is at most one. In particular the maximum is unique for each vector, at the same index, and \(t\le2\). At every other index the entries of \(f\) are at most \(1/b\), and those of \(g\) at most \(1/a\). Thus
\[
\|f\|_2\|g\|_2
\le\sqrt{(a^2+(q-1)/b^2)(b^2+(q-1)/a^2)}
=t+\frac{q-1}{t}.
\]
This function is convex on \([1,2]\), so its maximum there is at an endpoint: \(q\) or \((q+3)/2\). This proves (1).

The scalar constant itself is exact. Constant vectors of ones give ratio \(q\). Taking \(f=g=(\sqrt2,1/\sqrt2,\ldots,1/\sqrt2)\) gives normalized maximum one and norm product \((q+3)/2\). Sharpness for this coordinate kernel does not imply sharpness after the later relaxation \(1+e\le2^e\).

## 3. Why arbitrary correlations and asymmetry are covered

Say a positive kernel \(H:X\times Y\to(0,\infty)\) has constant \(C\) if
\[
\|f\|_2\|g\|_2\le C\max_{x,y} f(x)g(y)/H(x,y)
\]
for all nonnegative weights. If kernels \(H_1,H_2\) have constants \(C_1,C_2\), their product kernel on the product alphabets has constant at most \(C_1C_2\).

Indeed, suppose
\[
f(x_1,x_2)g(y_1,y_2)\le T H_1(x_1,y_1)H_2(x_2,y_2)
\]
for all four indices. Fix \(x_1,y_1\). Apply the \(H_2\) inequality to the slices to obtain
\[
F(x_1)G(y_1)\le T C_2 H_1(x_1,y_1),\qquad
F(x_1)=\|f(x_1,\cdot)\|_2,\quad G(y_1)=\|g(y_1,\cdot)\|_2.
\]
Applying the \(H_1\) inequality gives
\(\|f\|_2\|g\|_2=\|F\|_2\|G\|_2\le T C_1C_2\).
Iterating handles any finite number of factors. Neither the weights nor their supports are required to factor. The empty product is a singleton with constant one.

For one residue layer,
\[
1+e_i(x,y)\le 2^{e_i(x,y)}
=\prod_{j=1}^{2}H_i(x_{ij},y_{ij}),
\]
where \(H_i\) is the scalar equality kernel for \(q_i\) symbols. Therefore for indicator weights \(f=\mathbf1_{C_A},g=\mathbf1_{C_B}\),
\[
f(x)g(y)\le L^{-1}W(x,y)
\le L^{-1}\prod_{i,j}H_i(x_{ij},y_{ij}).
\]
Tensorization and (1) give
\[
L\sqrt{|C_A||C_B|}\le\prod_i C_{q_i}^2.
\]
Divide by \(N\). Since \(C_2/2=5/4\), while \(C_q/q=1\) for all \(q\ge3\), the one-layer theorem follows. The same argument actually proves the corresponding bound for all nonnegative weights satisfying \(f(x)g(y)\le T W(x,y)\).

## 4. Arbitrary finite depths

At a local prime of residue size \(q\), its quotient of depth \(k\ge1\) has \(q^k\) elements. Label the successive residue digits from least significant to most significant, choosing representatives of the residue field at each level, or equivalently labeling each branch of the \(q\)-ary residue tree. The truncated valuation
\[
\ell(x-y)=\max\{0\le j\le k:x\equiv y\pmod{\mathfrak P^j}\}
\]
is exactly the length of the initial common digit prefix. This includes \(x=y\), when \(\ell=k\); no infinite valuation is used in the finite code.

For a split pair of local coordinates put
\[
K(x,y)=1+\ell(x_1-y_1)+\ell(x_2-y_2).
\]
When \(q\ge3\), each prefix length is at most the total number of equal digit positions. Thus \(K\le2^{\ell_1+\ell_2}\) is at most the product of the scalar kernels \(H\) over all \(2k\) digit positions. Equation (1) and tensorization give weighted constant at most \(q^{2k}\), normalized factor one.

For \(q=2\), use the exact row sum instead. More generally, for every \(q\), the fraction of symbols \(y_j\) with \(\ell(x_j-y_j)\ge h\) is \(q^{-h}\), independent of \(x_j\), for \(1\le h\le k\). Summing these tails gives the row and column sum
\[
S=q^{2k}\left(1+2\sum_{h=1}^k q^{-h}\right).
\]
A nonnegative matrix with all row and column sums equal to \(S\) obeys
\[
\sum_{x,y}K(x,y)f(x)g(y)
\le
\sqrt{\sum_{x,y}K(x,y)f(x)^2}\,
\sqrt{\sum_{x,y}K(x,y)g(y)^2}
=S\|f\|_2\|g\|_2.
\]
If \(f(x)g(y)\le T K(x,y)\), multiply this inequality pointwise by \(f(x)g(y)\) and sum. It yields
\[
\|f\|_2^2\|g\|_2^2\le T S\|f\|_2\|g\|_2,
\]
so the weighted constant is at most \(S\), also when a norm vanishes. At \(q=2\), \(S/2^{2k}=3-2^{1-k}\).

Tensorize the \(q\ge3\) digit bound and the binary row-sum bound over the chosen primes, and apply the resulting inequality to code indicators as before. This proves the arbitrary-depth theorem. This deeper-prime argument was proposed independently by lean_environment and checked against the same weighted-kernel convention.

Finally any prime of \(F\) of absolute norm two lies over rational 2, with residue degree one. The fundamental identity \(\sum_{\mathfrak p\mid2}e_{\mathfrak p}f_{\mathfrak p}=d\) gives \(r_2\le d\); ramification does not increase this count. See J. S. Milne, *Algebraic Number Theory*, Theorem 3.34, https://www.jmilne.org/math/CourseNotes/ANT.pdf . The code inequalities themselves need no number-theoretic theorem.

## 5. Exact connection and exact limit of the obstruction

For a principal relative split pair \(\mathfrak p_i\mathcal O_K=\mathfrak P_i\bar{\mathfrak P}_i\), write \(\mathfrak P_i=(\pi_i)\), so \(\bar{\mathfrak P}_i=(\bar\pi_i)\). If a nonzero integral difference \(v\) has valuations \(a_i,b_i\) at this pair, the elements
\[
v\prod_i(\pi_i/\bar\pi_i)^{t_i},\qquad -a_i\le t_i\le b_i,
\]
are integral, have the same relative norm and the same complex modulus at every archimedean embedding, and give distinct valuation tuples. Norm-preserving roots of unity add the separate torsion factor. Thus the split pair provides at least \(a_i+b_i+1\) integral allocations. Residue agreement at a specified depth certifies the smaller lower bound \(1+\ell_i+\bar\ell_i\). Taking its minimum over the two mask supports is exactly the \(L\) studied above.

For a product disk window \(P_R\subset\mathbf C^d\), every difference lies in \(P_{2R}\) and its volume is \(4^d\operatorname{vol}P_R\). In a regime where code-window occupancies have their residue densities and the large-window point counts have their volume main terms, the best density benefit from the two sizes is at most \(\sqrt{|C_A||C_B|}/N\). The upper counting certificate based on this uniform allocation minimum accordingly gains at most \(G\), apart from separate terms such as torsion. The code component alone cannot offset the \(4^d\) price.

For finite windows the point occupancies are the **actual integers**
\[
\#\{z\in\mathcal O_K\cap P_R:\operatorname{res}(z)\in C_A\},
\qquad
\#\{z\in\mathcal O_K\cap P_R:\operatorname{res}(z)\in C_B\}.
\]
No equidistribution is asserted for moving fields, moving moduli, or a preasymptotic range of \(R\). If the support omits zero distances through a disjoint partition, residue words can still coincide; that does not change the certified truncated valuations. Other sources of actual norm multiplicity, nonuniform multiplicity by output, exceptional occupancy, additional arithmetic structure, or different geometric windows may change a true palette. An upper bound on this certificate's gain is not a lower bound on the true number of distances.

The scalar argument and tensorization were independently checked by root and lean_environment. The earlier binary Hamming-ball example remains consistent: its exponential gain about \((4/3)^r\) is below the present universal one-layer cap \((25/16)^r\).
