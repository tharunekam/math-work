# An entire separated exceptional tail is uniquely determined in a multiplicative window

Write \(W_d(F)=\sum_{I\subseteq F}(d)_{|I|}2^{\sum I}\) on distinct positive integer exponents. Call an exceptional support \(T\) successful when \(W_3(T)=W_1(S)\) for some **arbitrary finite** ordinary support \(S\). The ordinary support is unique by the low-bit decoder. The results below concern actual integer equalities.

* For fixed \(n,C\), there is \(J(n,C)\) with the following property. If two distinct successful \(n\)-element exceptional supports first differ at exponent \(f\), and both greatest exponents are at most \(Cf\), then their ordinary representations have at most \(J(n,C)\) common exponents below \(f\). Equivalently, after an ordinary common prefix of greater cardinality, a prescribed exceptional prefix below \(H\) has at most **one entire completion** through \(CH\).
* Fix \(b,r,C\), with \(r\ge1,C\ge1\). There is \(F(b,r,C)\) such that for every \(b\)-mark base \(B\) for which \(W_3(B)\) has no finite ordinary representation, and every \(H>F(b,r,C)(1+\sum B)\), there is at most **one \(r\)-element set** \(U\subseteq[H,CH]\) for which \(B\cup U\) is successful. The comparison is uniform even when the lower base varies.
* For fixed nonexact \(B,r,C\), among all successful \(r\)-mark tails with \(\max U\le C\min U\) and \(\max U\le X\), the number of full supports is \(o(\log X)\). If infinitely many occur and their minima are arranged in order, successive ratios tend to infinity. This allows all shapes in the window, including different tails with the same minimum.

For example the base \(\{a,a+1\}\) is nonexact for every \(a\ge1\), by the explicit prefix argument in [SparseRemoteSupports.md](SparseRemoteSupports.md). Hence the uniform statement applies with \(H\) greater than a constant times \(1+a\), even as \(a\) varies. For every fixed odd \(r\) these successful supports would fall in the wide adjacent branch of @kamijyojapan's registered question for all sufficiently large separation. The theorem does not exclude a lone successful completion. The general wide and narrow residuals remain open.

The earlier [sparse-remote theorem](SparseRemoteSupports.md) obtained a bounded collection of subset-sum hyperplanes in such a shell, and [the velocity-dimension theorem](VelocityDimension.md) further reduced its candidate dimension. For a single translated mark the [elementary spacing proof](SingleRemoteSpacing.md) already gives the third conclusion. Here the first differing bit compares full completions and treats an arbitrary fixed number of independently positioned remote marks. The original moment representation is due to @RoaringRagnar.

## Comparing the full ordinary orders

Suppose the first assertion fails for fixed \(n,C\). Choose a sequence of counterexample pairs with \(j\), the number of ordinary marks in their common prefix \(L\) below \(f\), tending to infinity. The prefix is shared: changing only exceptional exponents at or above \(f\) preserves the moment modulo \(2^f\); at each bit the ordinary insertion changes \(W_1\) by \(2^e W_2\) with odd multiplier. Let the two ordinary supports have \(a,b\) additional marks at or above \(f\).

Positivity gives \(\log_2 W_3(T)\le n C f+O_n(1)\). Thus \(a,b\) are bounded in terms of \(n,C\), \(j^2=O_{n,C}(f)\), and the least \(e_0\in L\) satisfies \(e_0=O_{n,C}(f/j)\) by its contribution \(j e_0\) to the full ordinary exponent sum. In particular \(f\to\infty\) and \(e_0=o(f)\). Pass to fixed \(a,b\).

For an arbitrary set \(L\) write
\[
 A_p(L)=\sum_{i=0}^{|L|}\frac{e_i(2^{-L})}{p^{\underline i}},\qquad p\ge |L|.
\]
Here \(e_i\) is the elementary symmetric polynomial. Removing the full-support factorial and dyadic power from a moment leaves this factor with \(p=j+d-1\) for \(W_d\) on \(j\) marks. All reciprocal sums are below 1. In particular \(1\le A_p\le2\) for \(p\ge2\). Adding distinct marks of reciprocal mass \(u'\) changes \(A_p\) by at most \(u'p/(p-1)^2\) for \(p\ge2\) whenever the final support has at most \(p\) marks: in degree \(i\) the change in the numerator is at most \(u'/(i-1)!\), and \(i!p^{\underline i}\ge p^i\).

The two exceptional supports have the same cardinality and the same prefix below \(f\); their normalized top factors therefore have ratio \(1+O_n(2^{-f})\). For the ordinary supports the new reciprocal masses are at most \(2^{1-f}\). Dividing the two moment equalities and cancelling their integer exponent sums accordingly gives
\[
       \frac{(j+b)!}{(j+a)!}\,
       \frac{A_{j+b}(L)}{A_{j+a}(L)}
            =2^s(1+O_{n,C}(2^{-f}))
                 \quad\text{for some integer }s.
\]

If \(a\ne b\), reverse the pair if necessary so that \(\ell=b-a>0\), and put \(p=j+a\), \(z=p+(\ell+1)/2\). With \(u=\sum_{e\in L}2^{-e}\), termwise monotonicity yields
\[
 A_p(L)-A_{p+\ell}(L)\ge
            u\,\ell/[p(p+\ell)] .
\]
The difference is also \(O_\ell(p^{-2})\): the difference of the single reciprocal terms has this size, and all terms of degree at least two in \(A_p\) sum to \(O(p^{-2})\). The product \((p+1)\cdots(p+\ell)=z^\ell(1+O_\ell(p^{-2}))\) by centering the factors and is at most \(z^\ell\) by the arithmetic-geometric mean inequality. Taking the positive \(\ell\)-th root therefore gives
\[
                         z=2^{s/\ell}+O_{n,C,\ell}(1/j).
\]

For completeness, pass to fixed \(s=\ell q+t\), \(0\le t<\ell\), with \(q\to\infty\). If \(t\ne0\), then \(\alpha=2\cdot2^{t/\ell}\) is irrational. The integer triple \((2z,2^q,1)\) has height \(O(2^q)\). Use the forms \(x-\alpha y,y,z_0\) at infinity and the three coordinate forms at 2. Their product is \(O(2^{-q})\), since the real error is \(O(1/j)=O(2^{-q})\). The \(S\)-adic Subspace Theorem places infinitely many triples in a fixed rational plane. Its coefficient of the first coordinate is nonzero since \(2^q\) is unbounded. Dividing the dependence by \(2^q\) forces \(\alpha\) rational. This is a contradiction. [Evertse, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)

If \(t=0\), proximity to the integer \(2^q\) excludes a half-integral \(z\) and forces integral \(z=2^q\) eventually. But the normalized product in the previous equality falls below \(z^\ell\) by a **relative** amount at least \(c_\ell u/p^2\). This follows from the strict complement deficit, \(A_p\le2\), and the arithmetic-geometric mean bound; it also covers \(\ell=1\). Since \(u\ge2^{-e_0}\), \(e_0=o(f)\) and \(p^2=O_{n,C}(f)\), this is larger than the permissible \(O(2^{-f})\) error. Thus \(a=b\).

## The first differing exceptional bit

Now both ordinary cardinalities are \(m=j+a\), and the displayed factorial comparison forces its power \(2^s\) to be 1. The actual full exponent sums on the two sides thus change by equal amounts between the two pairs. After these powers are removed, the ordinary top factors differ by \(O_{n,C}(2^{-f}/j)\), since all ordinary reciprocal bits below \(f\) coincide.

The exceptional top factors differ by at least \(c_n2^{-f}\). Indeed put \(p_0=n+2\) and let \(B'\) be the common exceptional prefix below \(f\). Expanding \(A_{p_0}\) in its new reciprocal weights, the constant is \(A_{p_0}(B')\), and the coefficient of their sum is at least \(1/p_0\). Terms of degree at least two in the new weights total \(O_n(2^{-2f})\), uniformly in the common prefix since its reciprocal sum is below 1. One remaining tail contains \(f\); the other, with at most \(n\) marks, has reciprocal sum at most \((1-2^{-n})2^{-f}\). Their mass difference is at least \(2^{-f-n}\), proving the lower bound. The top factors lie between 1 and 2, so the same mismatch holds for their relative changes. This contradicts the two exact moment equalities and proves the prefix criterion.

## Uniformity in the lower base

Write \(A=W_3(B)\) and \(s=\sum_{e\in B} e\), so that \(\log_2(2+A)=O_b(1+s)\). If \(A\) has no finite ordinary representation, then for each fixed \(J\), the first \(J+1\) exponents selected by its infinite ordinary decoder are all \(O_J(\log_2(2+A))\). At any finite prefix \(P\) the next bit is \(\nu_2(A-W_1(P))\). Its exponent is at most \(\log_2\max(A,W_1(P))\), and insertion gives \(W_1(P\cup\{e\})=W_1(P)+2^eW_2(P)\), where \(W_2(P)\le(|P|+1)W_1(P)\). Induction gives the bound. For \(H>F(b,r,C)(1+s)\) choose \(F\) large enough that this decoder already has more than \(J(b+r,C)\) marks below \(H\). Every successful completion shares that prefix, so two different completions would violate the first assertion at their first differing exponent \(f\ge H\). The argument gives an existence bound for \(F\), without a claimed effective numerical value for the Subspace-Theorem threshold.

Finally fix a nonexact base. If two remote minima \(h\le h'\le Lh\) with \(h\to\infty\) occur, both complete \(r\)-sets lie in \([h,CLh]\). The second assertion rules this out for each fixed \(L\), including two different supports at the same minimum. Hence distinct successful supports have superlinearly separated minima, and taking logarithms gives the last count.

[Exact rational complement fixtures](verify_remote_shell_uniqueness.py) · [Verification results](remote-shell-uniqueness-check.json). The replay checks 1,785 tail estimates, 60 comparisons at the first differing bit, and 375 factorial corrective inequalities. It supplements the proof and makes no claim to exhibit a successful moment collision.
