# A single relaxation window and a uniform twenty-ninth-twentieths sufficient dimension

For every \(m\ge n\ge k\ge2\), the entire physical matching disk \(|u|<1\), \(u=kz/(mn)\), is zero-free as soon as
\[
                        m\ge C k^{29/20}\log(2k),                             \tag{1}
\]
with one absolute constant. This sharpens [the surplus-uniform stage approximation](STAGE_APPROXIMATION_FULL_DISK.md). We use its equations (2)--(5), its finite logarithms, and the same terminal disjoint-set partition identity. The substantive change is that discrepancies in all the low orders decay across the *same* interval in the stage index. The individual approximate logarithms also admit a uniform coefficient bound on that interval's far side.

Write \(\Lambda=\log(2k)\). In view of the four-thirds theorem, \(\beta=(n-k)/n\ge k^{-7/20}\) is already covered up to a possible extra logarithm at equality. To avoid that loss, use instead \(\beta\ge k^{-17/50}\): then \(4/3+17/150=217/150<29/20\), and the strict power absorbs the logarithm. The complementary region has \(b=n-k\le2 k^{33/50}\) for large \(k\). Likewise \(|1-u|\ge k^{-9/20}\) is covered by \(j|\gamma_j|=O(k^{9/20})\) and \(dS_{j,d}/j\le9\). Hence we work in
\[
       b\le2 k^{33/50},\qquad |1-u|\le k^{-9/20},
       \qquad \theta=k/m\le1/30.                                               \tag{2}
\]
Use
\[
              J=\lfloor k^{39/50}\rfloor,\quad D=\lfloor k^{1/10}\rfloor,
              \quad N=\lfloor k^{21/200}\rfloor .                             \tag{3}
\]
As before, fixed small \(k\) are covered by increasing \(C\).

## Degree-dependent Cauchy radii

On the complex \(J/4\) neighborhood of \([J,k]\), the functions appearing in the exact difference equation (5) of the stage proof satisfy
\[
        |g(z)|+d|G(z,d)|\le C k^{33/50},\qquad
        B_{z,1}=\frac{z}{1-z/m}.
\]
Indeed \(g=(z/(b+z))(b+(1-v)z)/(1-z/m)\), where \(v=(n/k)u\), and \(J\gg b\). For degree \(d\le D\) reserve \(N+5\) successive Cauchy strips of width \(w_d=k^{67/100}/d\), shrinking the complex neighborhood in each strip. Their total width is at most
\[
 (N+5) k^{67/100}(1+\log D)=O(k^{31/40}\log k)=o(J).
\]
Thus the construction and its conclusions are valid on at least the \(J/8\) neighborhood of the segment. All \(w_d\) tend uniformly to infinity. A difference or a backward unit shift costs one strip exactly as before. Each occurrence of \(-G(\cdot,d)\Delta\) has norm at most
\[
               2C k^{33/50}/(d w_d)\le k^{-1/200}                             \tag{4}
\]
for sufficiently large \(k\).

Construct \(\widetilde L_d=\sum_{p=0}^{N-1}(-G\Delta)^p\widetilde B_d\) by consecutive degrees, using \(\widetilde Y_\ell=-\ell\widetilde L_\ell(z-1)/z\) and the same source \(P=-Y\Delta L+(1+Y)(e^{-\Delta L}-1+\Delta L)\). At degree one the leading term \(B_{z,1}\) has bounded first difference: its derivative is \(1/(1-z/m)^2\). The remainder after this leading term is uniformly \(O(k^{33/50})\), since the initial product \(G\Delta B_1\) has this bound and the other terms contract by (4). One further Cauchy strip of width \(w_1\) therefore shows
\[
       \|\Delta\widetilde L_1\|+
       \| \widetilde Y_1\|+\|\widetilde L_1/z\|=O(1).
\]
For the two divided values use \(B_1/z=O(1)\) and \(k^{33/50}/J=o(1)\).

At \(2\le d\le D\), \(\|\widetilde L_d\|\le (2Ck^{33/50}/d)\|\widetilde P_d\|\). Thus each of \(\|\Delta\widetilde L_d\|,\|\widetilde Y_d\|,d\|\widetilde L_d/z\|\) is at most \(C'\|\widetilde P_d\|\), using (4) and \(k^{33/50}/J=o(1)\). The same scalar majorant \(H=A t+C' H^2/(1-H)^2\) now has absolute \(A,C'\), so all these coefficients, \(\widetilde P_d\), and the coefficients of \((1+\widetilde Y)e^{-\Delta\widetilde L}-1\), are bounded by \(C_1^d\). The telescoping residual of the finite sum therefore satisfies
\[
           |(1+G\Delta)\widetilde L_d-\widetilde B_d|
                              \le \epsilon_k:=\exp(-k^{103/1000})              \tag{5}
\]
uniformly in \(d\le D\). Indeed (4) to power \(N\) beats the possible \(k C_1^d\) factor, since \(103/1000<21/200\) and \(D=k^{1/10}+O(1)\).

## A common relaxation weight at all low degrees

For \(J<j\le2J\) the same direct estimate (10) of the stage proof gives
\[
  -\log|A_{j,d}|\ge c\,\frac{d(b+d)}{(b+d+J|1-u|)^2}
                       \ge c_0\, k^{3/25}/J\qquad (1\le d\le D).              \tag{6}
\]
If \(b\), \(d\), or \(J|1-u|\) dominates, multiplication by \(J\) gives respectively a lower bound \(cJ/b\), \(cJ\), or \(c/(J|1-u|^2)\). In (2)--(3) the first and third are both at least \(c' k^{3/25}\). Set \(\alpha=c_0 k^{3/25}/J,\ \rho=e^{-\alpha},\ \xi_j=\rho^{\min(j-J,J)}\) for \(j\ge J\). Using \(|A_{j,d}|\le1\) after \(2J\), (6) gives
\[
             \prod_{p=i+1}^j|A_{p,d}|\le \xi_j/\xi_i
                    \quad(J\le i\le j\le k,\ 1\le d\le D).                   \tag{7}
\]
The same decreasing weight works at every degree.

For integer rows \(j\ge J\) put \(e_{j,d}=L_{j,d}-\widetilde L_d(j)\), \(\sigma=k^{-5}\), \(E_{j,d}=\sigma^d|e_{j,d}|\). The coarse physical bounds from the stage proof, \(k(Ck)^\ell\), show that the sums of the absolute \(\sigma\)-weighted coefficients through degree \(D\) of the two series \(Y,\Delta L\) are bounded by one, for both the physical and approximate solutions. The estimate includes \(Y(J)\) and \(\Delta L(J)\) because \(D<J-1\). Consider the algebra of series cut off at degree \(d-1\) with norm \(\sum_{\ell<d}\sigma^\ell|c_\ell|\), using ordinary series products when extracting degree \(d\). For instance the full weighted sum through degree \(d\) of a product of the truncated inputs is at most the product of their norms, by the triangle inequality. On these norm-one balls the map
\[
 (Y,T)\longmapsto -YT+(1+Y)(e^{-T}-1+T)
\]
has an absolute Lipschitz constant, by the telescoping product identity and the exponential series. The omitted degree-\(d\) inputs do not affect its degree-\(d\) output. Since \(d/j\le1\), for every \(j>J\)
\[
  \sigma^d |P_{j,d}-\widetilde P_d(j)|
     \le C D\max_{\ell<d}
             (E_{j,\ell}+E_{j-1,\ell}),                                      \tag{8}
\]
where the right side is zero for \(d=1\). This uniformized coefficient comparison is important; applying an unweighted coefficient norm separately at every degree would lose an unnecessary factor exponential in \(D^2\).

The initial \(E_{J,d}\) are at most one. Subtract the two difference equations and use \(|1+G|\ge1\), (5), (7), (8), and \(|g|/d\le C k\). By induction on \(d\) there is an absolute \(C_2\) with
\[
             E_{j,d}\le (C_2 k^4)^d(\xi_j+\epsilon_k)
                    \qquad(J\le j\le k,\ d\le D).                            \tag{9}
\]
For detail, each lower-degree forcing at \(i>J\) costs at most \(C k D(C_2 k^4)^{d-1}(\xi_i+\xi_{i-1}+2\epsilon_k)\). The possible shift obeys \(\xi_{i-1}\le2\xi_i\). Summing at most \(k\) terms with multiplier \(\xi_j/\xi_i\) costs at most \(C k^2D(C_2 k^4)^{d-1}(\xi_j+\epsilon_k)\), since \(\xi_j/\xi_i\le1\). The residual costs \(k\epsilon_k\), and the initial term costs \(\xi_j\). These fit in (9), including \(d=1\) without lower-degree terms. This proves the common-window estimate.

At \(j\ge2J\) the actual unweighted errors are thus at most \(\exp(-k^{101/1000})\) for all \(d\le D\) and large \(k\): \(\xi_{2J}=\exp(-c_0 k^{3/25})\), while \(\sigma^{-D}(C_2k^4)^D=\exp(O(D\log k))\). Using \(X=(1+Y)e^{-\Delta L}-1\) and the same weighted-norm Lipschitz argument for \(j\ge2J+1\), then removing the weight, gives
\[
                  |X_{j,d}|+d|L_{j,d}|/j\le C_3^d
                         \quad (d\le D,\ j\ge2J+1).                          \tag{10}
\]
In particular the true low-order coefficients far enough along the matching process have an absolute geometric bound even when the tilt approaches the first pole and the relative surplus tends to zero together.

## The full terminal sum

For \(j\le2J+1\) the local estimates \(2A(8AB)^{d-1}\), \(A=C\Lambda,\ B=C\sqrt{2J+1}\), from (13) of the stage proof still apply. Combining them with (10) and the degree-one bound, take \(A_0=C\Lambda,\ K=C k^{2/5}\) for the low-degree majorant \(A_0 K^{d-1}\): \(\sqrt{J}=O(k^{39/100})\). For \(d>D\) the physical response is bounded by \(C\sqrt{k/d}\le C' k^{9/20}\). Using
\[
 H=\frac{A_0 t}{1-Kt}+C' k^{9/20}\frac{H^2}{1-H}
\]
and the same terminal labelled-set deletion as in the stage proof proves (1).
