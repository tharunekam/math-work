# Actual collisions with one remote exceptional mark have superlinear spacing

Fix any finite exceptional base \(B\) of positive exponents. Put \(A=W_3(B)\), \(D=3W_4(B)\). For \(H>\max B\), call \(H\) successful if the actual integer \(W_3(B\cup\{H\})=A+D2^H\) equals \(W_1(S)\) for some finite ordinary support \(S\). Its cardinality, exponent height and spacing are unrestricted.

If the list is infinite and \(H_i\) are its increasing elements, then
\[
                  H_{i+1}/H_i\longrightarrow\infty.
\]
In particular the number of successful \(H\le X\) is \(o(\log X)\). This sharpens the [previous \(O(\log X)\) bound](SparseRemoteSupports.md) for one translating mark. The same earlier article already proves that successes are finite when \(A\) has a finite ordinary representation. Our new argument treats the nonexact base. It is elementary and allows isolated numerical equalities.

For the registered wide H1, take for example a fixed even-cardinality base containing the required adjacent pair. For all sufficiently large \(H\) the resulting exceptional support is odd, adjacent and outside every narrow window. The theorem also holds without those parity and adjacency hypotheses. It does not prove the wide H1 for arbitrary exceptional supports.

## A dyadic moment forced to be irrational

There is a unique binary support \(S_\infty\) on the positive exponents with \(W_1(S_\infty)=A\) in the dyadic integers. Adding the least undecided exponent \(e\) changes \(W_1\) by \(2^eW_2\) with odd multiplier, so its bit is determined modulo \(2^{e+1}\). All integer moments of an infinite support have well-defined dyadic limits by this same insertion formula. Suppose \(S_\infty\) is infinite, and let \(S_H=S_\infty\cap[1,H)\). For all large \(H\), positivity and \(W_1(S_H)=A\bmod 2^H\) give \(W_1(S_H)\ge A+2^H\). All ordinary solutions at a successful \(H\) have exactly this low prefix. Adding any exponent at least \(H\) now increases the value by at least \(2^H W_2(S_H)>D2^H\). Thus every sufficiently large success satisfies
\[
                         W_1(S_H)=A+D2^H
\]
as ordinary positive integers. On an infinite successful sequence \(j=|S_H|\to\infty\), and \(j=O(\sqrt H)\) by the full-support term and \(\sum_{e\in S_H}e\ge j(j+1)/2\).

Write \(W_2(S_H)/W_1(S_H)=j+1-\delta\). In the subset probability distribution with weights \(|I|!\,2^{\sum I}\), \(\delta\) is the mean number omitted. Let \(e_0=\min S_\infty\). For \(j\ge2\),
\[
       \frac{2^{-e_0}}{2j}\le\delta\le\frac{j}{(j-1)^2}.
\]
After division by the full-support term the contribution of sets omitting \(i\) marks is \(e_i(2^{-S_H})/j^{\underline i}\le j^{-i}\). This follows from \(\sum 2^{-e}<1\) and \(i!\,j^{\underline i}\ge j^i\). The normalizing sum is therefore at most 2; the single-omission contribution is at least \(2^{-e_0}/j\). Summing \(i j^{-i}\) gives the other bound.

If \(W_2(S_\infty)=P/Q\) were rational with \(Q>0\), the integer \(QW_2(S_H)-P\) would be divisible by \(2^H\). At successes its quotient is
\[
 QD(j+1)-QD\delta+O_{A,P,Q}(j2^{-H}).
\]
Since \(j^2 2^{-H}\to0\) and \(\delta\asymp_B1/j\), this is strictly between two consecutive integers for all sufficiently large successes. This contradiction proves that \(W_2(S_\infty)\), and hence the odd dyadic number \(U=-D/W_2(S_\infty)\), is irrational whenever there are infinitely many successes.

## The next entire block is determined

Let \(Y_H\) be the binary word with bit at \(e-H\) for each occupied exponent \(H\le e<2H\) of \(S_\infty\). Modulo \(2^{2H}\), every term using at least two marks in this block vanishes, as do marks beyond it. The linear part of the moment gives
\[
  A=W_1(S_\infty)\equiv A+D2^H+2^H W_2(S_H)Y_H\pmod{2^{2H}},
             \quad  Y_H=U\bmod 2^H .
\]
The first bit is occupied since \(U\) is odd. For a greater success \(H'\), the ordinary prefix contains \(S_H\) and the new mark \(H\). Its moment is at least \(W_1(S_H)+2^H W_2(S_H)>A+D2^{2H}\), giving \(H'>2H\). Consequently all the \(\operatorname{popcount}(U\bmod2^H)\) marks in this next block already lie in \(S_{H'}\). Its full-support term gives
\[
 H'+O_B(1)=\log_2 W_1(S_{H'})
           \ \ge\ H\,\operatorname{popcount}(U\bmod2^H).
\]
An irrational dyadic integer has infinitely many occupied positions. These prefix populations grow without bound, proving the superlinear spacing. Taking logarithms, the gaps between successive \(\log H_i\) tend to infinity, which gives the little-oh counting conclusion.

## One additional irrationality condition

In fact \(1,W_2(S_\infty),W_3(S_\infty)\) must be linearly independent over \(\mathbb Q\) on any infinite successful sequence. Let \(u_H=\sum_{e\in S_H}2^{-e}\), with real limit \(u_\infty\). That limit is irrational: an eventually periodic nonterminating binary expansion has positive digit density, whereas the prefix populations obey \(j=O(\sqrt H)\) along successes; the support is infinite so the expansion cannot terminate.

For fixed \(d\), divide \(W_d(S_H)\) by \((d)_j2^{\sum S_H}\). Its complement expansion is
\[
 1+\frac{u_H}{j+d-1}
   +\frac{e_2(2^{-S_H})}{(j+d-1)(j+d-2)}
   +O_d(j^{-3}).
\]
The preceding geometric bound makes this remainder uniform. Dividing the expansion at \(d=3\) by that at \(d=1\) yields
\[
 W_3(S_H)/W_1(S_H)=\binom{j+2}2-u_H+O(1/j).
\]
Suppose \(aW_2(S_\infty)+bW_3(S_\infty)+c=0\) with integer coefficients. Replace the infinite moments by their low prefixes, divide by \(2^H\), and subtract the integer \(D[a(j+1)+b\binom{j+2}2]\). The result is integral and tends to \(-bDu_\infty\). Therefore \(b=0\), and the irrationality already proved gives \(a=c=0\).

[Finite verifier](verify_single_remote_spacing.py) · [Exact results](single-remote-spacing-check.json). It independently decodes 255 base moments and tests 10,958 exact high-block identities and omission inequalities through precision 96. It uses the odd slope actually extracted from each prefix for these algebra tests. None of the tested prefix slopes matched the separate fixed target \(3W_4(B)\). The proof above handles arbitrary fixed bases without relying on that finite observation.
