# A limit on cropping any nearly square cyclic Sidon parent

Let \(S\) be a \(b\)-element Sidon set in \(\mathbb Z/M\), so each nonzero directed difference occurs at most once. Fix integers \(1\le d\le K\le M\), and put \(a=K-d+1\). If a particular \(K\)-interval contains \(Y\) marks, then

$$
d\left(\frac{ba}{M}-Y\right)_+^2
\le \left(1-\frac dM\right)
\left((b-1)a+a^2\left(1-\frac{b^2}{M}\right)\right).
\tag{1}
$$

For each residue \(t\), let \(W_t=|S\cap(t+[0,a-1])|\). Its mean is \(ba/M\). In the expansion of \(\sum_t W_t^2\), the \(a\) diagonal terms each contribute \(b\). For a pair of different offsets the two corresponding marks have fixed nonzero difference, so at most one translation contributes. It follows that

$$
V:=\sum_t(W_t-ba/M)^2
\le ba+a(a-1)-(ba)^2/M.
$$

Inside the specified \(K\)-interval, the \(d\) consecutive starting points \(D\) give \(d\) subintervals of length \(a\). Every mark occurs in at most \(d\) of these, so \(\sum_{t\in D}W_t\le dY\). The centered \(W_t\) sum to zero over the period. Cauchy–Schwarz applied to \(1_D-d/M\) gives

$$
\left|\sum_{t\in D}(W_t-ba/M)\right|^2
\le d(1-d/M)V.
$$

These inequalities prove (1) even when \(d=M\). In particular the right side is nonnegative, including when \(M<b^2\).

More precisely, write \(D\) for the nonzero residues missing from \(S-S\). In the second-moment calculation, the exact difference between the upper bound on \(V\) and \(V\) itself is \(\sum_{h\in D}|I_a\cap(I_a-h)|\). The companion integer verifier checks this equality and the centered Cauchy–Schwarz inequality on 1,414 normalized nonempty parents through order 19, including 3,461,434 choices of length, smoothing width, and translation.

**Uniform consequence.** Consider any sequence \(b\to\infty\), \(\sqrt b=o(r)\), \(r=o(b)\), \(M=b^2+o(rb)\), and \(K=rb\). Set \(\mu=bK/M\) and \(B=b-1+(K/M)(M-b^2)_+\). For any \(0<\eta\le1\), take \(d=\lceil\eta K\rceil\). Then \(a\ge(1-\eta)K\), \(a\le K\), \(d\ge\eta K\), and the variance bound is at most \(aB\). Consequently every window satisfies

$$
Y\ge (1-\eta)\mu-\sqrt{B/\eta}.
$$

Here \(\mu\sim r\) and \(B=o(r^2)\), uniformly in \(S\). In particular \(B/\mu^2\to0\). For all sufficiently large \(b\) choose \(\eta=(B/\mu^2)^{1/3}\) to obtain \(\mu-2(B\mu)^{1/3}\le Y\). The smallest window count is also at most \(\mu\) by averaging. The maximum number \(C_S(M-K)\) retained in a complementary interval therefore satisfies

$$
C_S(M-K)=b-r+o(r),\qquad
\sqrt{M-K}-C_S(M-K)=\left(\tfrac12+o(1)\right)r.
$$

The second identity follows from \((b-\sqrt{M-rb})/r=(b-(M-b^2)/r)/(b+\sqrt{M-rb})\). All estimates are independent of the parent. They cover arbitrary choices of cyclic Sidon sets, generators and placements at every allowed order. For \(M=b^2+O(b)\), the explicit error in the minimum count is \(O((br)^{1/3})\).

If an integer Sidon set in this interval has size at least \(\sqrt{M-rb}-o(r)\), it contains at least \((1/2-o(1))r\) marks outside every such cropped parent. Indeed the number of new marks is at least the difference of the two cardinalities. The global extremal function allows those changes, and also allows entirely different modular representations or integer constructions. No result on the separation of prime powers is assumed.
