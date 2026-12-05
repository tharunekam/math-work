# Ordinary carries and periodic digit masks

Let A be a set of nonnegative integers, q a positive integer, and D a subset of {0,…,q−1} of size d. Put B = {qa+i | a∈A, i∈D}. Write r for the ordered representation function. Let L_s count ordered pairs (i,j) in D² with i+j=s and U_s those with i+j=q+s, for 0≤s<q. Use r_A(−1)=0. Then
[
 r_B(qm+s)=L_s r_A(m)+U_s r_A(m-1).
]
Each low digit is uniquely determined by its summand. The integer carry is 0 or 1, and the remaining high pair is an ordered representation of m or m−1 respectively. This includes m=0. The Lean file gives the explicit bijection between representations and these two rows.

Suppose r_A(n)/log n tends to c>0. Since log(qm+s), log m and log(m−1) are asymptotic as m tends to infinity, the subsequence of the normalized r_B in residue s has limit c(L_s+U_s). The same conclusion holds if each lifted column uses its own fixed integral high-coordinate translation a↦a+t_i, with a finite correction at the initial boundary: each of the finitely many digit pairs simply changes the high count to r_A(m−u) for a fixed u. Deleting finitely many summands changes every ordered representation count by a bounded amount.

In the unrestricted mask D={0,…,q−1}, all residue limits are qc. Thus every positive integral multiple of an attainable coefficient is attainable. For a nonempty proper mask with q>1 the normalized rows have a definite spread. Writing C_s=L_s+U_s,
[
 rac1qsum_s(C_s-d^2/q)^2
  ge rac{d^2(q-d)^2}{q^2(q-1)}.
]
Indeed C is the cyclic convolution of the digit indicator with itself. Its unnormalized discrete Fourier transform is the square of the transform of that indicator. Parseval gives the centered sum of squares as q⁻¹ times the sum of the fourth powers of the nontrivial Fourier magnitudes. Their squared magnitudes sum to qd−d². Cauchy–Schwarz on the q−1 nontrivial characters proves the bound. Equality holds precisely when those magnitudes are constant. In particular, a periodic digit thinning of this kind cannot turn a positive witness into another positive witness with a smaller coefficient. This fixed-mask calculation leaves open varying masks and arbitrary sets.

Only the carry decomposition is encoded in the companion Lean file. The limiting and Fourier claims here are ordinary mathematical deductions.
