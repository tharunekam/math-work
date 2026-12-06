# Primitive displacement sets and intrinsic spacing of higher sums

Let \(A\) be an \(n\)-site \(B_h\) set in an abelian group, let \(S\) be any finite subset of that group, and let \(R_r(S)\) count ordered pairs of vertex multisets of size \(r\) having disjoint supports and signed sum difference in \(S\). If \(t=r\ell\le h\), then
\[
            R_r(S)^\ell\ \le\ 2^{2t}(t!)^2 n^{(2t-h)_+}\,|\ell S|.
\]
The colouring, fixed positions and multiset decoding in *HigherSumModulusSaturation.md* work without any integral ordering: the aggregate difference of an ordered \(\ell\)-tuple is an element of \(\ell S\), with no diameter estimate needed. In particular when \(D\) is any set of distinct nonzero oriented vertex differences from a \(B_h\) row, \(B_2\) gives \(R_1(D)=|D|\) and
\[
             |\ell D|\ \ge\ |D|^\ell/
                   \bigl(2^{2\ell}(\ell !)^{2}n^{(2\ell-h)_+}\bigr)
             \qquad(1\le\ell\le h).
\]
This applies to arbitrary subsets of the difference labels, without assuming small span or an arithmetic progression.

Now specialize to any integer \(B_h\) row and take \(\lfloor 2h/3\rfloor\le k\le h\), where \(h\ge2\). Let \(U=kA\), \(K=\binom{n+k-1}{k}\). For \(1\le r\le k\) choose \(\ell_r\ge1\) with \(h-k\le r\ell_r\le k\) and set \(L=\max_r\ell_r\). For every positive integer \(H\), if \(C(H)\) counts unordered pairs of distinct labels in \(U\) at distance at most \(H\), then
\[
       C(H)\ \le\ C_h n^k\sum_{r=1}^{k}
                 (H/n^{h-k})^{1/\ell_r}.
\]
Indeed take \(S=\{1,\ldots,H\}\) in the primitive formula. Then \(|\ell_r S|\le \ell_r H\). The exact common-multiset cancellation formula gives \(C(H)=\sum_{r=1}^k \binom{n+k-r-1}{k-r} R_r(S)\), with orientation by increasing physical labels. The inequality \(h-k+(2r\ell_r-h)_+\le r\ell_r\) proves the bound. No assumption on the physical diameter appears.

As \(H/n^{h-k}\to0\), the proportion of \(k\)-sum labels having any other label at distance at most \(H\) is \(O_h((H/n^{h-k})^{1/L})\). At and above that scale the thickened sumset satisfies
\[
             |U+\{0,\ldots,H-1\}|\ \ge\
                        c_h \min(Hn^k,n^h).
\]
To see this count the multiplicities of the \(K\) translated intervals. Their first moment is \(KH\). Their second moment is bounded by \(H(K+2C(H))\), because each intersecting unordered pair contributes at most \(2H\). Thus their union has at least \(K^2H/(K+2C(H))\) lattice sites. For \(H/n^{h-k}\le1\) this is also \(KH(1-O_h((H/n^{h-k})^{1/L}))\). For larger \(H\), bound each summand in the estimate for \(C(H)\) by \(H/n^{h-k}\).

For \(h=3,k=2\) the exact nonzero shift bound of *QuadraticPairResidueScale.md* improves the first estimate to \(C(H)\le nH\). Hence every finite \(B_3\) row has
\[
          |2A+\{0,\ldots,H-1\}|\ \ge\ K^2H/(K+2nH).
\]
In particular smoothing the unordered pair cloud on an interval of length \(n\) already covers a positive multiple of \(n^3\) sites for every row, including rows of arbitrary diameter. The general statements also cover the triple cloud of \(B_5\) at scale \(n^2\). For \(k=h\), the subunit asymptotic statement is vacuous for positive integer \(H\); the thickened bound remains valid. These restrictions do not settle Erdős 41.
