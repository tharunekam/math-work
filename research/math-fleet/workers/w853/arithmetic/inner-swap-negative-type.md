# Exact negative-type threshold for the innermost band swap

Let \(A_t(i,j)=|i-j|+t({\bf1}_{|i-j|=1}-{\bf1}_{|i-j|=2})\) on \(0,\ldots,n-1\), \(0\le t\le1\). For every \(n\) this matrix is strictly conditionally negative definite when \(t\le1/2\): its quadratic form on every nonzero vector of coordinate sum zero is strictly negative. No larger parameter interval is valid in every size. At the fully swapped endpoint there is already a positive zero-sum quadratic form in dimension eight.

Here is a finite sum-of-squares identity. Extend a zero-sum real vector \(c\) by zero to the integers, put \(s_i=\sum_{j\le i}c_j\), and set \(z_i=(s_{i-1}+s_{i+1})/2\). All three sequences have finite support. Then
\[
 -\tfrac12c^{\mathsf T}A_tc
 =(1-2t)\sum_i s_i^2+
   2t\left(\sum_i z_i^2+\sum_i(z_{i+1}-z_i)^2\right).
\]
For the distance matrix alone, write each distance as its number of separating unit cuts. The contribution of each cut to \(c^{\mathsf T}D c\) is \(-2s_i^2\) by zero total sum. Write \(r_k=\sum_i s_i s_{i+k}\), so \(r_{-k}=r_k\). From \(c_i=s_i-s_{i-1}\), we get \(\sum_i c_i c_{i+k}=2r_k-r_{k-1}-r_{k+1}\). Therefore the left hand side is \((1+t)r_0-3tr_1+3tr_2-tr_3\). On the right \(\sum z_i^2=(r_0+r_2)/2\) and \(\sum z_i z_{i+1}=(3r_1+r_3)/4\), giving the identical polynomial. At \(t=1/2\), \(z=0\) would force \(s_{i+2}=-s_i\) for every integer. Finite support then forces \(s=c=0\). Strict negativity follows everywhere on \([0,1/2]\).

For sharpness take the pattern \(c=(1,-1,-1,1)\) repeated \(m\) times. Its prefix pattern is \((1,0,-1,0)\) repeated \(m\) times. The averaged sequence \(z\) has just two boundary entries of magnitude \(1/2\), so the three square sums are \(2m,1/2,1\). In particular
\[
 -\tfrac12c^{\mathsf T}A_tc=2m(1-2t)+3t .
\]
For every \(t>1/2\) this is negative as soon as \(m>3t/[2(2t-1)]\). In the fully swapped case \(m=2\) gives \(c^{\mathsf T}A_1c=2\).

For \(0\le t\le1/2\), every principal submatrix on at least two sites has exactly one positive and all other eigenvalues strictly negative, by restriction to its zero-sum subspace and positivity of its all-ones quadratic form. Its determinant thus has the alternating distance-matrix sign. This permits positive principal-minor partition expansions on the first half of the interpolation. Reaching the second half requires additional control of the signed terms. The computation in [inner-swap-negative-type.js](inner-swap-negative-type.js) compares the two integer quadratic forms on a basis and its pairwise sums.
