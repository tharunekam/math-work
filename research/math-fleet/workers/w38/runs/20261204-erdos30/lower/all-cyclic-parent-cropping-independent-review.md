# Independent review of the cyclic-parent crop bound

The reviewed source is **all-cyclic-parent-cropping.md**, SHA256 **825ae93869c51de7ab00861e390f08454b519ff2314650bd801d2461b9a3f751**. This is an ordinary mathematical review.

For each nonzero \(h\), the number of ordered pairs of marks differing by \(h\) is zero or one. Thus the unnormalized second central moment of the length-\(a\) count is exactly
\[
(b-1)a+a^2(1-b^2/M)-\sum_{h\text{ missing},\,h\ne0}|I_a\cap(I_a-h)|.
\]
Each of the \(d\) inner arcs is contained in the specified \(K\)-arc. Its count is at most \(Y\). The indicator of these \(d\) starting sites minus its mean has squared norm \(d(1-d/M)\). Cauchy–Schwarz gives (1) with the stated positive part and factor, including \(d=M\).

For \(d=\lceil\eta K\rceil\), \(1\le d\le K\) and \(a=K-d+1\ge(1-\eta)K\). The second moment is at most \(aB\) for either sign of \(M-b^2\). Since \(d\ge\eta K\), the deviation term is at most \(\sqrt{B/\eta}\). At \(K=rb\), \(M-b^2=o(rb)\), \(r=o(b)\) imply \(M/b^2\to1\) and \(K/M\sim r/b\). Hence \(B=b-1+(K/M)(M-b^2)_+=o(r^2)\) if \(\sqrt b=o(r)\). The choice \(\eta=(B/\mu^2)^{1/3}\) eventually lies in \((0,1]\) and gives total loss at most \(2(B\mu)^{1/3}=o(r)\). The minimum is at most the mean by averaging all placements. Finally,
\[
(b-\sqrt{M-rb})/r=(b-(M-b^2)/r)/(b+\sqrt{M-rb})\longrightarrow 1/2.
\]

All bounds depend only on the stated numerical parameters and therefore hold for arbitrary choices of Sidon parent, generator and placement in each period. The conclusion concerns the best single complementary arc at these orders. I found no gap in the finite estimate, rounding or asymptotic quantifiers.
