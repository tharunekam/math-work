# Favorable first-order corrections to the natural pair contribution

For the nine order groups covering \(125\le n\le399\), the finite trace and entry-moment calibrations used by the normal W853 primary verifiers already imply the following stronger upper bounds for the normalized natural permanent. No exact permanent calculation, angular grid, distributional tail comparison or Gaussian random variable is required for this upper estimate. Each of the nine comparisons is an exact rational implication from the listed calibration bounds. The primary perturbed comparisons are separate.

| Orders | Upper | Primary comparison |
|---|---:|---:|
| 125–139 | 1.197259866 | 1.20150 |
| 140–169 | 1.196210866 | 1.19955 |
| 170–199 | 1.194936696 | 1.19755 |
| 200–219 | 1.194251709 | 1.19640 |
| 220–259 | 1.193954209 | 1.19587 |
| 260–314 | 1.193527075 | 1.19511 |
| 315–349 | 1.193590332 | 1.19708 |
| 350–374 | 1.193292874 | 1.19640 |
| 375–399 | 1.193130080 | 1.19601 |

## Polynomial setting

Write \(J=\mathbf1\mathbf1^T/n,\ S=U D U,\ D_{ij}=|i-j|\) with \(U\) a positive diagonal and \(S\mathbf1=\mathbf1\), and \(B=J-S\). Then \(B\mathbf1=0,\ B_{ii}=1/n,\ B\succeq0\). For a direct check of positivity, fix \(x\perp\mathbf1\), choose \(\lambda\) so that \(a=U(x+\lambda\mathbf1)\) has sum zero, and use
\[
 x^T Sx+n\lambda^2=a^T D a=-2\sum_{r=1}^{n-1}(a_1+\cdots+a_r)^2\le0.
\]
Indices here run from \(1\) to \(n\). Thus \(|B_{ij}|\le1/n\) and \(\operatorname{tr}B=1\).

Use \(Z=B^{1/2}g\) with independent white circular Wick coordinates, \(p_j=\sum_i Z_i^j,\ e_k=e_k(Z)\), and \(\langle f,h\rangle={\mathbb E}f(g)\overline{h(g)}\). Every moment used here has a finite positive realization at a sufficiently large prescribed degree (658a26fa1086e1a2f3acccf8abcb09ea4d877d19). As in e6919c45f47b2e1bc52f66fe9d24eeb1209f65e1, \(H=\operatorname{per}S/(n!/n^n)\le\sum_{k\ {\rm even}} A_k\|e_k\|^2\), \(A_k=n^k/(n)_k\), where \(\|f\|^2=\langle f,f\rangle\). The normalized norm \(\|f\|/\sqrt{k!}\) at degree \(k\) is submultiplicative. The centered vector has \(p_1=0\). Only real symmetric \(B\) is needed.

## Sign of the two first corrections

Let \(k=2m\). In the expansion of \(\exp(\sum_{j\ge2}(-1)^{j-1}p_jt^j/j)\), the term with \(m\) blocks is \((-1)^mP\), \(P=p_2^m/(2^m m!)\). Exactly two types have \(m-1\) blocks: one \(p_4\) and \(m-2\) pairs, or two \(p_3\)'s and \(m-3\) pairs. Their signs are \((-1)^{m-1}\). Call the sum of those monomials with their positive coefficient magnitudes \(Q\). Terms whose block multiplicities would be negative are absent.

For any real homogeneous polynomial \(f\) of degree \(2m\) in the white coordinates,
\[
 \langle P,f\rangle={\mathbb E}_{\mathbb R}f(X)
\]
where \(X\) has the real Wick moments of covariance \(B\). Indeed \(p_2=g^T B g\), and the real moment generating identity through degree \(2m\) has coefficients given by \(\exp(x^TBx/2)\); equivalently pair the \(2m\) labels into unordered pairs with the \(2^m m!\) symmetries. For a finite construction take independent copies of \(\sqrt2\operatorname{Re}g\), with complex Wick degree at least \(2m\), and apply \(B^{1/2}\). Their real odd moments vanish and their \(2j\)-th moments are \((2j)!/(2^j j!)\) by binomial expansion. Both types of monomials in \(Q\) are nonnegative on every real input: \(p_2,p_4\ge0\), and \(p_3^2\ge0\). Hence
\[
 \langle P,Q\rangle\ge0 .
\]
No termwise positivity for general signed Eulerian graph contractions is used.

## Bounds for the remaining terms

Let \(b_j\ge\|p_j\|/\sqrt{j!}\) for \(j\ge2\). The ledger takes \(b_j=\hat d_j\hat v^{j-2}\), with \(\hat v\ge n^{-1/2}\). Write \(T\ge\operatorname{tr}B^2,\ F\ge\operatorname{tr}B^4,\ O=0.506\ge F^{1/4}\). One may always take \(\hat d_j\ge\sqrt T\), since
\(\|p_j\|^2/j!=\sum B_{i l}^{j}\le n^{2-j}T\). For orders 125–314 the existing entry calibration allows \(\hat d_j\ge\sqrt{.066},\sqrt{.160},\sqrt{.074},\sqrt{.104}\) for \(j=3,4,5,\ge6\), respectively, and \(\hat d_2\ge\sqrt T\). The last case follows from the even sixth moment and \(|nB_{il}|\le1\). Each notation for \(\hat d_j\) here means we choose that square root rounded upward. Orders 315–399 use only \(T,F\). The inputs and their order ranges are specified in receipt.json and the stock files cutoff-N-calibration.js and natural-entry-moments.js; the normal source pack is blob 384e4c66e0cc4a2d05ce5bf244863714c8624bcf.

The full unsigned scalar series is \(c_k=[t^k]\exp(\sum_{j\ge2} b_jt^j/j)\); it is computed by Newton recurrence. Set
\[
 p_m=\frac{b_2^m}{2^m m!},\quad
 r_m=c_{2m}-p_m,\quad
 v_m=r_m-\frac{b_4p_{m-2}}4-\frac{b_3^2p_{m-3}}{18}
\]
using zero contributions where a subscript is negative. These are exact sums of upper bounds over explicit sets of partitions; subtracting one of the selected sums removes exactly its own upper bound from the total. For \(e_{2m}=(-1)^m(P-Q+V)\) this gives \(\|{-Q+V}\|\le\sqrt{(2m)!}\,r_m\) and \(\|V\|\le\sqrt{(2m)!}\,v_m\).

Diagonalize \(B\). For \(a_m=\|P\|^2\), the product formula is
\[
 a_m=[z^m]\prod_i(1-\lambda_i^2z)^{-1/2}.
\]
For instance each white coordinate contributes the coefficients \((2j)!/(2^{2j}(j!)^2)\) by the circular Wick rule; cross terms with unequal coordinate multiplicities vanish. Thus an upper \(h_m\) follows by setting \(h_0=1,\ 2m h_m=\sum_{j=1}^m T_j h_{m-j}\) with \(T_1=T,\ T_j=FO^{2j-4}\) for \(j\ge2\). Expanding the squared norm and dropping the nonpositive term \(-2\langle P,Q\rangle\) gives
\[
 \|e_{2m}\|^2\le h_m+2\sqrt{h_m(2m)!}\,v_m+(2m)!\,r_m^2 .
\]
All quantities on the right are nonnegative. For \(k\le K\) the factor \(A_k\) is bounded at the lower order endpoint.

## Tail and checks

The root-of-unity coefficient bound and the binomial mode estimate in e6919c45f47b2e1bc52f66fe9d24eeb1209f65e1 give \(A_k\|e_k\|^2\le7\sqrt{k}\,h_k^{\rm hom}(B)\), with the complete homogeneous symmetric polynomial \(h_k^{\rm hom}\). At radius \(7/4\), the generating product is at most \((1-7O/4)^{-1/O}<81\), by convexity, \(\operatorname{tr}B=1,\ 1-7O/4>1/9,\ 1/O<2\). The degrees above \(K\) contribute at most \(7\cdot81\sqrt{K+1}(4/7)^{K+1}\). The checker uses exact fractions and \(10^{-12}\) upward square-root rounding, with no numerical diagonalization. Run \`node check.cjs\` for all nine rows.

These bounds certify the baseline permanent comparison conditional on the stated geometric moment inputs. They do not cover perturbed matrices or replace the independent medium and small displacement inequalities.
