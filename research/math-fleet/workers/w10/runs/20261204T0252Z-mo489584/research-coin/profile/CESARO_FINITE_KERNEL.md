# Obtaining the zero-class profile from one sequence of ordinary averages

Suppose every nonnegative integer has a unique shortest coin multiset \(R(n)\), with \(f(n)=|R(n)|\le K\). At zero take the empty multiset. Assume \(S\) is unbounded. This proof produces only the period data the full contradiction needs.

For every pair \(i,j\) of nonnegative integers, the sequence
\[
       D_N(i,j)=\frac1N\sum_{0\le t<N}|f(t+i)-f(t+j)|
\]
is bounded between zero and \(K\). By successive subsequence selection for the countably many pairs, followed by taking a diagonal, choose one increasing sequence \(N_\nu\to\infty\) along which **every** \(D_N(i,j)\) has a limit \(D(i,j)\). This is an ordinary pointwise limit on a countable set. The limit is nonnegative, symmetric, is zero on the diagonal, and satisfies the triangle inequality. Translating both arguments by a fixed \(b\) changes the finite average by at most \(2Kb/N\), so \(D(i+b,j+b)=D(i,j)\).

For a denomination \(s\), the integer increment \(f(t+s)-f(t)\) is at most one. It equals one exactly when \(s\) occurs in \(R(t+s)\), by appending and deleting a summand and using uniqueness. The mean of the increment on \([0,N)\) tends to zero by the same endpoint estimate. Hence
\[
        D(0,s)=2\lim_{\nu\to\infty}N_\nu^{-1}
                      \#\{0\le t<N_\nu:s\in R(t)\}.
\]
Here replacing \(t+s\) by \(t\) in the indicator sum costs at most \(2s/N_\nu\). The identity \(|v|=2\max(v,0)-v\) also proves existence of the displayed indicator limit. The sum of \(D(0,s)\) over any finite list of different denominations is at most \(2K\): at most \(K\) different denominations occur in each optimum. It follows that \(D(0,s)\to0\) as \(s\to\infty\) through \(S\).

## Finite kernel using isolation of a maximal rank

Say that \(x\) is representable modulo \(D\) in at most \(h\) coins when a multiset of at most \(h\) denominations has sum \(t\) with \(D(x,t)=0\). We use the following induction: if \(x\) is not representable in **fewer than** \(h\) coins modulo \(D\), there is some \(\delta>0\) such that every sum \(t\) of at most \(h\) coins satisfies \(D(x,t)=0\) or \(D(x,t)\ge\delta\). For \(h=0\) there is only the empty sum. For a new bound \(h+1\), assume \(x\) is not representable with \(h\) coins. By the preceding induction stage its distance from every such sum is at least some \(e>0\). Choose \(B\) such that \(D(0,s)<e/2\) when \(s\in S\), \(s\ge B\). If a word of at most \(h+1\) contains such an \(s\), remove it; the sum of the remaining word differs in distance by at most \(D(0,s)\), giving a gap of at least \(e/2\) from \(x\). Otherwise its total lies in \([0,(h+1)B]\), where the finitely many strictly positive distances from \(x\) have a uniform positive lower bound. This proves the induction.

Choose the least \(L\) for which every nonnegative integer is representable modulo \(D\) with at most \(L\) coins; \(L\le K\) by actual representability. If \(L=0\), the kernel already contains every integer. If \(L>0\), some \(x\) is not representable with fewer than \(L\) coins. Its isolation gap applies to a word of at most \(L\) representing \(x+s\) modulo \(D\), for every \(s\in S\). By symmetry, triangle and translation invariance, the distance of this word's total from \(x\) equals \(D(x,x+s)=D(0,s)\). Since \(D(0,s)\to0\), every sufficiently large denomination belongs to the kernel.

Let \(p\) be the smallest positive integer of distance zero from zero. One exists by unboundedness of \(S\). The natural kernel is closed under addition and subtraction of a smaller member, by triangle and translation invariance. Euclidean division then identifies it with the multiples of \(p\). Thus all but finitely many coins are divisible by \(p\), and \(D(0,p)=0\).

## Excluding every infinite progression of submaximal zero-class ranks

Let \(H\) be the eventual limsup of \(f\) on multiples of \(p\). Because the ranks are bounded integers, \(H\) occurs infinitely often and all sufficiently large multiples have rank at most \(H\). Choose \(K+1\) distinct divisible denominations with maximum \(B\). At every sufficiently large multiple of rank \(H\), at least one of these coins is missing from its optimizer. Subtracting that missing coin must leave rank at least \(H\): otherwise appending it yields a strictly better payment or an optimum that contains the missing coin. The new multiple is large enough to have rank at most \(H\), and so has rank \(H\). Starting arbitrarily far out and descending in these bounded positive steps shows that every sufficiently late interval of length \(B+1\) contains a multiple of rank \(H\).

Let \(E_p=\{t:f(t+p)\ne f(t)\}\). Its frequency on \([0,N_\nu)\) tends to zero since its indicator is bounded by \(|f(t+p)-f(t)|\). Every fixed translate has the same zero limiting frequency. A sufficiently large multiple \(n\) with \(f(n)<H\) has a multiple of rank \(H\) within bounded distance to its right. At least one of the finitely many intervening \(p\)-steps fails to preserve rank, so all such \(n\) lie in a finite union of translates of \(E_p\). They have frequency zero on these same prefixes. In particular they contain **no** full infinite arithmetic progression of positive step: such a progression has a positive limiting frequency along every sequence of initial intervals. This suffices for the signed bad-partner proof on the zero class. It makes no claim about the upper Banach density of the profile failures and uses no invariant-mean, ultrafilter, or Baire category theorem.
