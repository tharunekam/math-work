# A linear long-side threshold on the full disk for fixed shorter-side aspect ranges

Fix \(0<B_0\le B_1<\infty\). There is a constant \(C(B_0,B_1)<\infty\) such that for every integer rank and board satisfying
\[
 k\ge2,\qquad 1+B_0\le n/k\le1+B_1,\qquad m\ge C(B_0,B_1)k,
\]
the original normalized physical matching transform \(F(u)\), \(u=kz/(mn)\), has no zero on \(|u|<1\). Its natural numerator is nonzero on the closed unit disk. The sides may be transposed. In particular, the threshold for the long side is linear for every fixed nonsaturated shorter-side aspect ratio. The constant depends on the indicated aspect range.

We prove a *fixed* cap at the first pole. Combined with the [complemented interval theorem](COMPLEMENTED_CLUSTER_DISK.md), which already excludes its complement at a linear threshold, this covers the entire disk. All constants below depend only on \(B_0,B_1\), unless marked absolute. In estimates an upper bound denoted by \(C\) can increase from line to line.

## Integrate V and then the independent U spacings

Set \(B=(n-k)/k,\ c=1+B,\ \tau=k/m,\ \theta=n/m,\ A=n(1-u)\). Take \(\tau\) sufficiently small that \(\theta\le1/4\), and work at \(|u|\le1,\ |1-u|\le\delta_0\), with a sufficiently small positive constant \(\delta_0\le1/2\) to be fixed below. Thus \(\Re A\ge0\). In the [reverse count process](REVERSE_COUNT_PROCESS.md) index U expiries by the number \(e=0,\ldots,k-1\) already expired, with \(s=k-e\) and
\[
 \lambda_e=Be+(1-e/k)A,\quad
 v=c-A/k,\quad r_e=(n-k+s)/m,\quad w_e=v-r_e,\quad
 q_e=r_e/w_e,\quad z_0=1+q_0=v/w_0 .
\]
For real \(0<u<1\), U spacings are independent exponentials \(\Delta_e\) of rates \(\lambda_e\); the V lifetimes are iid exponential of rate \(v\). Condition on the ordered U spacings. Each label's contribution to \(F/H_0\) is its conditional expectation of \(\exp\{\int_0^{\min(U_i,V_i)}r_{e(t)}dt\}\), where \(H_0=\prod_{s=1}^k(1-s/m)/(1-a_su)\), \(a_s=ns/[k(n-k+s)]\). The V variables are independent. Define \(C_0=1\), \(C_j=\exp(-\sum_{e<j}w_e\Delta_e)\). Integrating the survival probability of \(V_i\) shows that the label expiring at U event \(i\) has factor
\[
  1+\sum_{e=0}^{i-1} q_e(C_e-C_{e+1})
   =z_0\left[1-\sum_{j=1}^i\alpha_{ij} C_j\right],\quad
  \alpha_{ii}=q_{i-1}/z_0,\quad
  \alpha_{ij}=(q_{j-1}-q_j)/z_0\ (j<i).                                  \tag{1}
\]
Indeed on a spacing the cumulative V-discounted integrand has initial value \(r_e C_e\) and exponential rate \(w_e\). For a choice of one endpoint \(j_i\in[1,i]\) on each selected site \(i\in S\subseteq[k]\), write \(p_e=\#\{i\in S:j_i>e\}\). The joint moment of the \(C_{j_i}\) is the ordered product
\[
 M(S)=\prod_{e:p_e>0}\frac{\lambda_e}{\lambda_e+p_e w_e}.
\]
It depends on both the chosen sites and their endpoints. Introduce a scalar \(t\) multiplying each selection. Equation (1) and the independent spacings give
\[
 Z(t)=\sum_{S\subseteq[k]}(-t)^{|S|}\sum_{j_i\le i}\left(\prod_{i\in S}\alpha_{i j_i}\right)M(S),
 \qquad Z(1)=F/(H_0 z_0^k).                                                 \tag{2}
\]
The endpoint sums start at 1 and the empty weight equals one. All identities in (1)–(2) after integration are rational identities and so hold at the complex parameters under consideration by continuation. Below the nonempty denominators \(\lambda_e+p w_e\), \(p\ge1\), have nonzero modulus throughout the cap, including \(A=0\). Since \(|q_e|\le C\tau\), \(|q_e-q_{e-1}|=|v|/(m|w_e w_{e-1}|)\le C/m\), and \(1/|z_0|\le C\), both the maximum row sum and maximum column sum of \((|\alpha_{ij}|)\) are at most \(C\tau\).

## Conditional insertions have summable absolute mass

Write \(K=1+|A|\). If an existing selection has counts \(p_e\) (nonnegative and nonincreasing), inserting an endpoint \(j\) multiplies its moment by
\[
 M_j(p)=\prod_{e<j}D_e(p_e),\qquad
 D_e(h)=\frac{\lambda_e+h w_e}{\lambda_e+(h+1)w_e}.
\]
For \(A=0\), all nonempty moments are zero from the \(e=0\) factor, so \(Z(t)=1\); henceforth \(A\ne0\). We claim, uniformly over all such backgrounds,
\[
 \max_j|M_j(p)|\le C,\qquad \sum_{j=1}^k |M_j(p)|\le C(K+p_0).              \tag{3}
\]
First, by decreasing \(\delta_0\) we have \(|A|/k\le1/16\), \(\Re w_e\ge B+1/2\), and \(|\arg w_e|\le1/8\). For \(e\le k/2\) the two summands of \(\lambda_e\) have nonnegative real-part alignment and \(1-e/k\ge1/2\); for \(e\ge k/2\) use \(\Re\lambda_e\ge B e\) and \(|A|\le k/16\). Therefore
\[
 |\lambda_e|\ge c_*(|A|+e),\qquad
 |\lambda_e+h w_e|\ge c_*(|A|+e+h)\quad(h\ge0)                           \tag{4}
\]
for some \(c_*>0\), the latter using the uniform angular separation from opposite rays. Now \(\Re(\lambda_e\overline{w_e})\ge-|\Im A|^2/k\ge-C|\lambda_e|^2/k\). Squaring \(D_e(h)\) and using (4) in its denominator gives \(|D_e(h)|^2\le1+C/k\) for all \(h\ge0\). This proves the first claim in (3) and the same constant bound for any subproduct.

For all \(e\ge E=\lceil C_0(K+p_0)\rceil\), with \(C_0\) large, put \(X_e=\lambda_e/w_e+p_e\). Then
\[
 X_e/e=\frac{B}{w_e}+\frac{(1-e/k)A}{e w_e}+\frac{p_e}{e}.
\]
The positive real \(B/(c-r_e)\) ranges in a fixed compact subinterval of \((0,1)\), since \(c-r_e\ge B+3/4\). The distance of the displayed expression from that subinterval is at most \(C(\delta_0+C_0^{-1})\). Choose \(\delta_0\) sufficiently small and \(C_0\) sufficiently large. Then \(\Re(e/X_e)\ge1+3\omega\) for some fixed \(\omega>0\), while \(|e/X_e|\le C\). Since \(D_e(p_e)=X_e/(X_e+1)\), the elementary expansion \(\log|1+1/X_e|=\Re(1/X_e)+O(e^{-2})\) implies \(|D_e(p_e)|\le\exp[-(1+\omega)/e]\), after increasing \(C_0\). Thus past \(E\) the prefix bound improves to \(C(E/j)^{1+\omega}\). Summation proves (3), also when \(E\ge k\).

At a new insertion the sum over every admissible new site and endpoint of the absolute activity times its conditional moment factor is therefore at most \(C\tau(K+p_0)\), by the column sum of (1). A configuration of size \(l\) has \(p_0=l\). Counting its \(l!\) possible insertion orders bounds the absolute degree-\(l\) coefficient sum in (2) by \((C\tau)^l(K)^{\overline l}/l!\), where the superscript denotes the rising factorial. In particular
\[
 \max_{|t|\le2}|Z(t)|\le e^{C\tau K},\qquad |Z(1)-1|\le e^{C\tau K}-1         \tag{5}
\]
for all sufficiently small \(\tau\), by the binomial series. Set \(r_i=\sum_{j\le i}|\alpha_{ij}M_j(0)|\) for the singleton activity mass at site \(i\); here the argument 0 means an empty background. The row and column estimates and (3) give
\[
                       \max_i r_i\le C\tau,\qquad \sum_i r_i\le C\tau K .     \tag{6}
\]

## Connected contributions through a fixed fraction of \(K\)

We use only degrees \(l\le N=\lfloor \epsilon K\rfloor\), for a sufficiently small constant \(\epsilon>0\). In this section take \(K\) larger than a fixed constant. For fixed distinct sites \(S\) with specified endpoints, write a product over its nontrivial subsets
\[
 M(S)=\prod_{i\in S}M_{j_i}(0)\prod_{T\subseteq S,\ |T|\ge2}\exp(H_T).
\]
This identity follows by finite differences on the Boolean lattice. More explicitly, take \(f_e(h)=-\int_0^h w_e/(\lambda_e+s w_e)\,ds\), the continuous logarithm of \(\lambda_e/(\lambda_e+h w_e)\) starting at zero. For \(r=|T|\), \(H_T=\sum_{e<\min_{i\in T}j_i}\Delta^r f_e(0)\) where \(\Delta f(h)=f(h+1)-f(h)\). Indeed each \(f_e(p_e)\) is the sum of its forward differences indexed by the subsets of the \(p_e\) covering labels. By the integral formula for a repeated finite difference, (4), and \(r\le\epsilon K\), we have
\[
 |H_T|\le C^r(r-1)!\sum_{e\ge0}(|A|+e)^{-r}
       \le C_1^r (r-2)!/K^{r-1}\qquad (2\le r\le N).                       \tag{7}
\]
For the second bound use the first term plus the integral of the decreasing function, \(|A|\ge K/2\), and \((r-1)/|A|\le2\). With \(\epsilon\) small and \(K\) large, (7) is at most one for all the indicated sizes, so \(|e^{H_T}-1|\le 2C_1^r(r-2)!/K^{r-1}\), enlarging \(C_1\) if necessary.

Expand \(\prod_T[1+(e^{H_T}-1)]\) as a sum of hypergraphs on \(S\), each chosen subset being an edge. On \(l\ge2\) sites, connectivity requires \(\sum_{\rm edges}(|T|-1)\ge l-1\), since an edge can unite at most \(|T|\) components. Take \(y=K/(D l)\ge1\) for a sufficiently large constant \(D\) and \(\epsilon\le1/D\). The sum of the absolute weights over connected hypergraphs on these fixed sites and endpoints is at most
\[
 y^{1-l}\prod_{T\subseteq S,\ |T|\ge2}[1+y^{|T|-1}|e^{H_T}-1|]
              \le e^{C l}(D l/K)^{l-1}.                                    \tag{8}
\]
Indeed the logarithm of the product is at most
\(\sum_{r=2}^l\binom lr y^{r-1}2C_1^r(r-2)!/K^{r-1}\le C l\)
by \(\binom lr\le l^r/r!\) and the geometric series for \(D>2C_1\).

For each nonempty set \(S\) of at most \(N\) sites define \(w(S)\) by summing over its endpoints the product of the signed singleton weights \(-\alpha_{i j_i}M_{j_i}(0)\) times the connected hypergraph sum, with its complex edge weights \(e^{H_T}-1\). A singleton has connected sum one. For any specified site \(i\), equations (6)–(8) give
\[
  \sum_{S\ni i,\ |S|=l}|w(S)|\le C r_i(C'\tau)^{l-1}\qquad(1\le l\le N).     \tag{9}
\]
For \(l\ge2\), keep the root singleton mass \(r_i\), use \((\sum_j r_j)^{l-1}/(l-1)!\) for the other distinct sites, and multiply by (8). The factor \(l^{l-1}/(l-1)!\) is at most an absolute constant to power \(l\).

## Recover the full physical partition

On a subset of available sites \(\Lambda\), let \(Y_\Lambda(t)\) be the partition function for disjoint nonempty sets \(S\subseteq\Lambda\) of at most \(N\) sites with activities \(t^{|S|} w(S)\). Put \(Y=Y_{[k]}\). Every hypergraph splits uniquely into its connected components, and its endpoint choices sum independently across these components. Consequently the Taylor coefficients of \(Y\) and \(Z\) at zero agree through order \(N\). No information about interactions involving more than \(N\) sites was used for this equality.

For \(|t|\le2\), deletion of a chosen site \(i\in\Lambda\) gives
\[
 \frac{Y_\Lambda}{Y_{\Lambda\setminus i}}-1
 =\sum_{S\subseteq\Lambda,\ i\in S}t^{|S|}w(S)
                 \frac{Y_{\Lambda\setminus S}}{Y_{\Lambda\setminus i}} .
\]
Starting from \(Y_\emptyset=1\), induct over \(|\Lambda|\). If preceding deletion ratios differ from one by at most \(1/2\), the quotient in each summand has modulus at most \(2^{|S|-1}\). Equation (9) thus bounds the modulus of the displayed difference by \(C r_i\le1/2\) after decreasing \(\tau\). This proves all deletion ratios are defined. Multiplying them in a fixed deletion order and using (6) gives, for \(|t|\le2\),
\[
                         e^{-C\tau K}\le |Y(t)|\le e^{C\tau K}.              \tag{10}
\]
Since the polynomial \(Z-Y\) vanishes to order at least \(N+1\) at zero, the maximum principle on \(|t|\le2\), (5), and (10) give
\[
                       |Z(1)-Y(1)|\le2^{-(N+1)}\,2e^{C\tau K}.
\]
Choose \(\tau\) so small that the right side is below \(e^{-C\tau K}\) for all \(K\) above a fixed \(K_0\). This is possible since \(N=\lfloor\epsilon K\rfloor\) and \(\epsilon\) was chosen independently of \(\tau\). For \(K\le K_0\), decrease \(\tau\) once more and use \(|Z(1)-1|<1\) from (5). This proves the physical normalized partition is nonzero throughout the fixed cap.

For completeness, the natural numerator on the cap equals \(Z(1)z_0^k\prod_s(1-s/m)\) times the unused physical factors with \(1\le d<s\le k\). Each such factor is \((\lambda_e+d w_e)/[(n-k+s)(1-d/m)]\), \(e=k-s\), which is nonzero by (4). The \(d=0\) factors cancel against \(H_0\), including at \(A=0\). On the rest of \(|u|\le1\), apply the complemented interval theorem with its positive fixed shorter-side surplus \(B_0\) and its fixed cap radius \(\delta_0\). Increasing \(C(B_0,B_1)\) to cover both requirements proves the theorem.
