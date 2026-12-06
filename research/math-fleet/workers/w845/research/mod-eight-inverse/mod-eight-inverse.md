# An inverse for nine signed partition rows at every binary precision

Work with the unshifted product \(\prod_{w=1}^9F_w(X^w)\), where \(F_w(0)=1\) and every other coefficient of \(F_w\) is a sign. Put \(D=\prod_{w=1}^9(1-X^w)\) and let \(p_n\in\{0,1\}\) be the unsigned partition coefficient reduced modulo two. A candidate target has the form \(C_n=p_n(1-2u_n)\), with \(u_0=0\). Every assertion below applies to infinite formal series or to their truncations through any degree.

## Separate equations at all precisions

Write \(F_w(z)=(1-2T_w(z))/(1-z)\) with \(T_w=(1-z)\sum_{j\ge1}b_{w,j}z^j\), where \(b_{w,j}\) indicates a negative sign. Set \(W=(1-DC)/2\). Its coefficients are integral and its constant term is zero. Over the two-adic integers define
\[
 \Lambda(V)=-\tfrac12\log(1-2V)=\sum_{k\ge1}(2^{k-1}/k)V^k.
\]
The coefficients belong to \(\mathbb Z_2\), since \(k-1-v_2(k)\ge0\). For every \(b\ge1\), the signed product equals \(C\) modulo \(2^{b+1}\) exactly when
\[
       \sum_{w=1}^9\Lambda(T_w)(X^w)=\Lambda(W)(X)\pmod {2^b}.
\]
Indeed the rational formal logarithm changes a product into a sum. Its normalized form \(\Lambda\) has leading coefficient one, so coefficient \(n\) of \(\Lambda(V)\) equals \(V_n\) plus a polynomial over \(\mathbb Z_2\) in earlier coefficients. Thus equality modulo \(2^b\) is equivalent before and after applying \(\Lambda\). Multiplication by \(D\) is invertible. Only powers with \(k-1-v_2(k)<b\) contribute at that precision. In particular \(\Lambda(V)=V+V^2+2V^4\bmod4\). For modulus eight in the normalized logarithm, the additional term is \((4/3)V^3\).

At degree \(n\) the new negative-sign indicators each enter this equation once, and the target indicator enters with coefficient minus one if \(p_n=1\). Complement the latter bit. For fixed earlier signs the possible variable contributions are the consecutive integers from zero to \(k+p_n\), with binomial multiplicities, where \(k=\#\{1\le w\le9:w\mid n\}\). Thus precision 32 on the signed product already identifies the only possible count class, since \(k+p_n\le10<16\). Finer precisions can reject that class. Allocations within it affect subsequent equations.

## A complete linear inverse modulo eight with one unfixed higher row

Fix \(w\in\{2,\ldots,9\}\), the other seven higher rows, and the ternary target. Their product \(Q\), excluding rows 1 and \(w\), is a unit. Let \(a_i\) be the unique literal signed first row that realizes the prescribed target modulo four when row \(w\) is all plus. Existence follows by solving the product for the first row modulo four. The quotient coefficients are odd because their reduction modulo two is the all-plus first row.

For every alternative row \(s_j=1-2b_j\), \(b_0=0\), the unique first-row lift modulo four is
\[
         A_{wi+r}=a_{wi+r}s_i\qquad(0\le r<w).
\]
Indeed changing \(b_i\) toggles the first-row sign bits at the weighted positions \(wi,\ldots,wi+w-1\). This follows directly by expanding the signed product to first order in two and multiplying by the inverse of the higher unsigned product, or by recognizing the factor \(X^{wi}(1-X^w)/(1-X)\).

Divide the target by \(Q\). For \(0\le r<w\), let \(K_r(n)\) be the coefficient at \(wn+r\) of \((C/Q-A^0/(1-X^w))/4\) modulo two, where \(A^0=\sum a_iX^i\). The numerator is divisible coefficientwise by four. Put \(g_i=(1-a_{wi+r})/2\) on this residue class. Then the original signed product realizes \(C\) modulo eight precisely when all the following **linear** equations hold over \(\mathbb F_2\):
\[
 K_r(n)=\sum_{i=0}^n(1+g_i+g_{n-i})b_i+
                 {\bf1}_{2\mid n} b_{n/2}.
\]
The coefficient of the two variable rows is \(\sum_{i+j=n}a_{wi+r}s_i s_j\). For \(i<j\) combine the two terms. The multiplier \(a_{wi+r}+a_{wj+r}\) is zero or twice a sign, and \((s_i s_j-1)/2\bmod2=b_i+b_j\). The diagonal does not change. The displayed last term deletes the diagonal introduced when writing a sum over all \(i\). This proves both directions, including signs and boundary indices.

With \(E=(1+z)^{-1}\), \(G_r=\sum g_i z^i\), and \(B=\sum b_i z^i\), the result is
\[
        K_r=E B+E(G_r\odot B)+G_rB+B(z^2),
\]
where \(\odot\) is coefficientwise multiplication. Gaussian elimination therefore decides any finite instance, and a consistent family through arbitrarily large horizons has an infinite solution by finite branching. If the fixed data give periodic \(G_r\) and rational \(K_r\), write \(B=\sum_{i<P}z^i B_i(z^P)\) for a common period. This gives finitely many equations over \(\mathbb F_2(z^P)\) involving the \(B_i\) and \(B_i^2\). This observation alone asserts no solution.

## The full quadratic form and its character test

All eight higher raw bit streams and the target signs on the support of \(p\) can be free simultaneously. Use the unique first-row lift modulo four. Denote by \(L_i\) its change in \(\mathbb F_2[X]\) on toggling input bit \(i\). At weighted degree \(d\),
\[
 L_i=X^d(1+\cdots+X^{w-1}) \quad\text{for a higher raw bit in row }w,
 \qquad
 L_i=X^d\prod_{w=2}^9(1+X^w)\quad\text{for a target bit}.
\]
Write \(t_i=(1+X)L_i\), calling each of the eight rows and the target a separate channel. The cleared residual \(q=(\prod_w(1-2T_w(X^w))-DC)/4\bmod2\) is a Boolean quadratic polynomial in the free bits in each output degree. For two distinct bits its mixed coefficient is
\[
      (1+X)(L_i\odot L_j)+
        {\bf1}_{\text{different channels}}\,t_i t_j .
\]
For the first summand, the integer representative of a bit sum modulo two contains the pair term \(-2\) on the overlap. The prefactor \(-2(1-X)\) for the first raw row gives the stated contribution after division by four. For the second summand expand the pairwise products \(4T_uT_v\) for \(u<v\). The bit in a higher channel changes both that channel and the first channel by \(t_i\). A target bit changes just the first channel. Contributions of a same-channel pair cancel. On distinct bits of a single higher row even the local overlap vanishes because their blocks are disjoint.

For a binary linear combination of the residual equations, let \(r\) be the rank of this alternating polar matrix. Its normalized Walsh sum is zero or has absolute value \(2^{-r/2}\). Completing the square on a pair of variables with a nonzero mixed coefficient proves the claim by induction. The remaining linear polynomial supplies a zero sum unless constant. A positive signed character sum would prove a solution for its horizon; ranks of sampled characters do not prove such a bound for all horizons. The verifier compares the formula with direct product coefficients. At degree 100 the single coefficient already has a nonzero Walsh sum of rank 192, below 200. This rules out the simplest assertion that every nonzero character of top degree \(n\) has rank exceeding \(2n\). It leaves open a bound that counts the exceptional characters.

These reductions decide individual finite instances or give constructive implications. They do not establish an infinite signed product of height one.