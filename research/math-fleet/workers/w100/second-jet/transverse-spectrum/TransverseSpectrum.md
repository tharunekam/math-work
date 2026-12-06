# An eigenvalue test for the full fourth-order midpoint symbol

Let \(c\) be a symmetric real cubic on a finite-dimensional Euclidean space \(E\), written as a vector-valued commutative product. Let \(e\) be unit with \(c(e,e)=c_0e\), \(c_0\ne0\). On \(T=e^\perp\), the self-adjoint map \(c(e,\cdot)\) has eigenvalues \(\lambda_i\) in an orthonormal basis. Write
\[
Q_c(J)(v)=2c(v,J_v(v,v))+5J_{c(v,v)}(v,v)-4J_v(v,c(v,v)).
\]
The argument \(J:E\to\operatorname{Sym}^3 E^*\) is arbitrary. No symmetry involving its first slot or trace assumption is imposed.

**Two sufficient tests for injectivity.**

1. Suppose every transverse eigenvalue is nonzero and \(\max_i|\lambda_i|<|c_0|/18\). For each eigenvalue \(r\) of multiplicity at least two, suppose no two transverse eigenvalues, counted with repetition, have sum \(3r\). Then \(Q_c\) is injective. Simple nonzero transverse spectrum automatically satisfies the sum condition. Another sufficient condition is that all transverse eigenvalues have one sign and the largest absolute value is less than \(3/2\) times the smallest.
2. Suppose all transverse eigenvalues equal \(t c_0\). Then \(Q_c\) is injective whenever
\[
 t(5t-1)(2t+1)(3t-1)(4t-1)
 (2t^2+4t-7)(34t^2-13t-5)\ne0 .
\]
Both tests apply with an arbitrary restriction \(c|_{T^3}\). A maximizing direction is unnecessary. In dimension one the pure-axis equation alone gives injectivity. These are sufficient tests. Higher equations can restore injectivity when a test fails.

For a connected \(C^1\) cubic field satisfying the quartic pointwise, reaching any cubic covered by either test forces the field to be constant. Injectivity of the full symbol is open. Hence the field has zero derivative near every point at which it has that same value. The fiber of the value is nonempty, open and closed.

### Filtration by the number of transverse slots

Use coordinate \(0=e\). A jet component \(J_{l;ijk}\) has grade equal to the number of its four indices in \(T\). A coefficient of the vector-valued quartic has five exterior indices, its output and its four inputs; use the same count to grade it. Each contraction with the cubic replaces one jet index \(h\) by two exterior indices \(a,b\). Its grade changes by
\[
1_{a\in T}+1_{b\in T}-1_{h\in T}.
\]
The possibly nonzero cubic coefficients are \(c_{000}=c_0\), \(c_{0ii}=\lambda_i\) and \(c_{ijk}\) with all three indices transverse. Their grade changes are nonnegative. Grade zero comes only from \(c_{000}\) and \(c_{0ii}\) with contracted transverse index. In particular the diagonal map preserves the entire multiset \(\alpha\) of transverse indices. At the least nonzero grade of \(J\), the corresponding diagonal block must annihilate those components.

Let \(j=|\alpha|\le4\), with multiplicities \(\alpha_i>0\). The four jet slots consist of \(4-j\) zeros and the entries of \(\alpha\). The free columns are the possible distinguished first slots, one per distinct index, including zero when \(j<4\). The output rows are obtained by adding one more zero to the multiset of four slots and selecting an output; the other four slots are the quartic inputs. Thus each block is small regardless of \(\dim E\).

### Grades zero through three

For reproducibility, an entry of the diagonal block is the coefficient of the matching quartic monomial in
\[
\sum_{h,a,b,d,f}
(2c_{iah}J_{b;hdf}
+5J_{h;iab}c_{hdf}
-4J_{a;ibh}c_{hdf})v_a v_b v_d v_f ,
\]
using the specified output \(i\) and a unit column of the jet. At grades at most three the blocks are square. Write \(B=c_0B_0+\sum_i\lambda_iB_i\). Exact integer expansion gives this table. In the last column \(D_\alpha(t)=\det B(1,t,\ldots,t)\), with \(D_1=2-6t-20t^2\), \(D_2=-28+16t+8t^2\) and \(D_3=-10-26t+68t^2\).

| Multiplicity partition | \(\det B_0\) | \(K_\alpha\) | \(D_\alpha(t)\) |
|---|---:|---:|---|
| empty | 3 | 0 | 3 |
| 1 | 2 | 18 | \(D_1\) |
| 2 | −28 | \(18/7\) | \(D_2\) |
| 1+1 | −224 | \(51/7\) | \((8-24t)D_2\) |
| 3 | −10 | 6 | \(D_3\) |
| 2+1 | −120 | \(34/3\) | \((12-48t)D_3\) |
| 1+1+1 | −1920 | 18 | \((12-48t)(16-64t)D_3\) |

Here \(K_\alpha=\max_r\sum_{i,l}|(B_0^{-1}B_i)_{rl}|\), obtained from integer replacement-column determinants divided by \(|\det B_0|\). Hence \(\|c_0^{-1}\sum_i\lambda_iB_0^{-1}B_i\|_\infty<1\) under the first test. All these blocks are then invertible. The last column proves their invertibility under the isotropic test. There are also wider certified intervals for the first test. Its bound on the magnitudes may be replaced by any one of these interval conditions on all the ratios \(\lambda_i/c_0\), retaining the nonzero-eigenvalue and eigenvalue-sum conditions:
\[
[-7/30,0],\qquad [-1/9,1/9],\qquad (0,1/6).
\]
For each multiplicity partition, substitute \(t_i=(A+(H-A)s_i)/D\) with \(0\le s_i\le1\) and clear \(D\) from the matrix entries. The integer verifier expands the determinant into the tensor-product Bernstein basis of degree equal to the matrix size in each variable. On the first two closed boxes every Bernstein coefficient has the sign of \(\det B_0\). On the third box the coefficients have that sign or are zero, and at least one has the indicated strict sign; all Bernstein basis weights are positive in the open box. The resulting nonvanishing certificates take 167 coefficients across the seven blocks for each interval. For other particular eigenvalues one can instead compute those seven types of actual finite block determinants directly at the relevant multisets.

### Grade four

Only all-transverse jet components remain. For \(u\in T\), put \(G=J_u(u,u)\) and \(\Lambda=c(e,\cdot)|_T\). The grade-four equations are
\[
2\Lambda G+10J_{\Lambda u}(u,u)-8J_u(u,\Lambda u)=0,\qquad
\langle\Lambda u,G\rangle=0 .
\]
They come respectively from tangent output and one normal input, and normal output with all tangent inputs. Terms involving \(c|_{T^3}\) have higher grade.

For a fixed multiset of four tangent indices, let \(J_i\) be the component with first slot \(i\). Define
\[
s=\sum_i\alpha_i\lambda_i,\qquad U=\sum_i\alpha_i J_i,\qquad
V=\sum_i\alpha_i\lambda_iJ_i .
\]
The normal-output equation gives \(V=sU\). In the row with tangent output \(i\), the other three tangent inputs have multiplicities \(n_l=\alpha_l-\delta_{il}\). Up to a common nonzero coefficient the tangent equation becomes \(\sum_l n_l(3\lambda_i+7\lambda_l-2s)J_l=0\). Thus
\[
(10\lambda_i-2s)J_i=(3\lambda_i+5s)U .
\]
Summation with weights \(\alpha_i\) gives \(8sU=23sU\), hence \(sU=0\). When \(s=0\) with all \(\lambda_i\ne0\), each \(J_i=3U/10\). Summing gives \(U=12U/10\), again implying \(U=0\). In every case \(V=U=0\), and a nonzero component requires \(\lambda_i=s/5\). At least two distinct such indices are required for their weighted sum to vanish. Conversely, for any two such indices, choosing \(J_i=\alpha_j,\ J_j=-\alpha_i\) and setting the other columns to zero gives a diagonal kernel. Removing one occurrence of each from the multiset leaves two eigenvalues with sum \(3(s/5)\). This is exactly the condition excluded above. Isotropic nonzero transverse spectrum excludes it immediately.

The grade-four proof covers all nonzero transverse eigenvalues of either sign. The first test can also be combined with any independently computed nonvanishing smaller-grade determinants by replacing its numerical \(1/18\) perturbation bound.

### Provenance and controls

The original quartic formula comes from JD Jones's work on Euclidean midpoint rigidity. The dimension-independent filtration, block computations and spectral tests are W100 additions. The grade-four normalization and resonance were independently reviewed by the W403 worker. The adjacent dependency-free JavaScript verifier expands the index expression, computes the integer determinants and perturbation ratios, and checks each of the 142 top-block coefficient formulas. The complete list of multiplicity partitions is independent of ambient dimension. The result is a mathematical criterion with exact arithmetic controls; no new catalog registration or Lean kernel verdict is asserted here.
