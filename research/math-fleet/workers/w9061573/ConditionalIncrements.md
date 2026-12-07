# Conditional finite increments can first fail at arbitrarily many moduli

Let the old head consist of all zero residues at primes \(\le P\). Choose a new block \(F\) consisting of all primes in \((P,2P]\), again with zero residues. For \(2P\le X<P^2\), the only integers through \(X\) struck by any selected subblock \(S\) after surviving the old head are those primes themselves. Indeed any extra multiple \(kq\) would have \(2\le k<P\), giving it an old prime divisor. Write \(\beta=\prod_{p\le P}(1-1/p)\), \(B_S=\prod_{p\in S}(1-1/p)\), \(W_S=\sum_{p\in S}1/p\). The observed, unnormalized harmonic increment is \(W_S\), whereas the full Haar increment is \(\beta(1-B_S)\). Thus the proposed finite bound “harmonic increment at most \(H_X\) times Haar increment” is equivalent, for \(S\ne\varnothing\), to
\[
T(S)=W_S/(1-B_S)\le \beta H_X.
\]

Take \(P=37,\ X=752,\ F=\{41,43,47,53,59,61,67,71,73\}\). All 510 nonempty proper subblocks satisfy the bound strictly. The nine-prime block violates it by a raw harmonic amount between 0.000575008 and 0.000575009. The floors of one million times the largest proper \(T\), the head threshold \(\beta H_X\), and \(T(F)\) are respectively 1067202, 1070883 and 1074654. [The exact Fraction verifier](verify_conditional_increments.py) enumerates all subsets and checks the actual integer trace.

This minimum violating order is unbounded. With \(a=1/q\), adding \(q\notin S\) increases \(T\) by
\[
\frac{aB_S(B_S^{-1}-1-W_S)}{(1-B_S)(1-B_S+aB_S)}>0.
\]
For large \(P\), \(W_S\le W_F=o(1)\), \(B_S\ge1/2\), and \(B_S^{-1}\ge e^{W_S}\ge1+W_S+W_S^2/2\). Also \(1-B_S\le W_S\). For nonempty \(S\), \(W_S/(W_S+a)\ge1/3\), so each increment is at least \(a/12\ge1/(24P)\). Every \(T(S)\) is between \(1\) and \(1+o(1)\) uniformly by the elementary inclusion–exclusion bounds. By Mertens' product theorem \(\beta H_{2P}\to e^{-\gamma}<1\) and \(\beta H_{P^2-1}\to 2e^{-\gamma}>1\). Consecutive values of \(\beta H_X\) in this range differ by \(o(1/P)\). Hence an integer \(X\) can be chosen with \(\max_{S\subsetneq F,\ S\ne\varnothing}T(S)\le\beta H_X<T(F)\). The prime number theorem gives \(\#F\sim P/\log P\).

This calculation rules out proving the sharp all-subblock inequality by checking only bounded-size subfamilies. It concerns normalization by \(H_X\), the harmonic mass of all integers through \(X\). The all-zero family itself has logarithmic density. The erasure of this small finite excess at later cutoffs is consistent with the positive density theorem for sets of multiples.


## Normalization by the actual old survivors

Use zero classes at the primes through 71 as the old head, and let \(X=349\). There are 51 old survivors, namely 1 and the primes between 71 and 349. Let \(A\) be their unnormalized harmonic mass. Add the classes \(4\bmod103\) and \(4\bmod109\). Their active hits among the 51 survivors are respectively \(\{107,313\}\) and \(\{113,331\}\). Their Haar conditional probabilities on old survivors are \(1/103,\ 1/109\), since these primes are new, and the conditional union probability is \(211/11227\). For each child the actual harmonic mass is strictly below \(A/p\), yet their union exceeds \(A(211/11227)\) by a quantity between \(81710\cdot10^{-9}\) and \(81711\cdot10^{-9}\). Thus even the proposed bound normalized by the observed old-survivor mass can fail jointly when each singleton passes. [Exact two-child verification](verify_conditional_survivors.py).


For this fixed head, cutoff and two new primes, \((4,4)\) is the only individually admissible pair producing joint failure. If \(h_i\) denotes an individual hit mass at modulus \(p_i\), let \(s_i=A-p_i h_i\). A joint failure with both singleton tests passing requires \(p_2s_1+p_1s_2<A\), even before subtracting the actual intersection mass. An empty hit cannot help a passing singleton violate the joint bound. In the exact search, 42 and 40 residues respectively have nonempty hits and nonnegative slack; the necessary condition leaves only residue 4 on each side. [Conditional.lean](Conditional.lean) verifies the two traces and the three rational inequalities in the Lean kernel.

For comparison, if the old moduli are at least two and the new moduli \(q\ge2\) are pairwise coprime and coprime to the old period, selecting at most one active point per new modulus cannot give this failure. With \(h\) its selected (union) harmonic mass and \(S=\sum 1/q\), one has \(h\le S\) by activation and \(A\ge1+h\) since 1 survives but is never a selected point. Thus \(h/A\le S/(1+S)\le1-\prod(1-1/q)\). The last inequality follows by expanding \(\prod(1-1/q)^{-1}\ge1+S\). Both new classes in the example have two observed hits.
