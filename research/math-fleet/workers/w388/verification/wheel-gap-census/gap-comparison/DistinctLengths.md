# The number of distinct actual gap lengths across subquadratic scales

Let \(K(x)=|\mathtt{Erdos854.gapSet}(\prod_{p\le x}p)|\) and let \(Y(x)\) be the registered residue-covering maximum. For every fixed \(0<\epsilon<1\) there is \(c_\epsilon>0\) such that for all sufficiently large \(x\),
\[
    c_\epsilon\min\{Y(\lfloor x/2\rfloor),x^{2-\epsilon}\}
               \le K(x)\le Y(x)+1.                                      \tag{1}
\]
The lower bound counts positive realized differences; it does not say that every even integer up to that threshold occurs. It addresses a quantity in the second part of Erdős 854 as a way to constrain 687(i). The arguments below apply at any covered trial height in the range, so no knowledge of the maximizing residues is required to state the comparison.

### Cheap sites on an actual cover

Set \(u=\lfloor x/2\rfloor\) and take
\[
 H=\min\{Y(u),\lfloor x^{2-\epsilon}\rfloor\},\quad
 L=\log x,\quad w=(H/x)L^6.
\]
The known superlinear lower bound implies \(H\ge x\) for all large \(x\). Restrict a genuine old cover to \([1,H]\). Its rows at primes through \(w\) leave a set \(U\) with
\[
                              |U|\gg_\epsilon H/\log w.                  \tag{2}
\]
Indeed \(w<u\) eventually and \(\log H/\log w>2+c_\epsilon\) uniformly. The ratio is smallest at the largest allowed \(H\), where its limit is \((2-\epsilon)/(1-\epsilon)>2\). Each squarefree intersection is one residue class with a rounding error of at most one. The lower one-dimensional linear sieve, with level \(H^{1-\delta_\epsilon}\) chosen to retain a fixed margin above 2, gives (2) by Mertens. If \(\log H/\log w\) is large, one may reduce the level so the sifting parameter is a fixed number above 2; this preserves negligible summed rounding error.

For \(t\in U\) charge every old row of a prime \(w<p\le u\) containing \(t\) its entire upper size \(H/p+1\). Write \(C(t)\) for the sum of these charges. Counting independently in each row gives
\[
 \sum_{t\in U} C(t)
       \le\sum_{w<p\le u}(H/p+1)^2
       \ll H^2/w+H\log\log x+x.
\]
At least half of \(U\) has individual cost at most twice the average. Retain these sites in \(A\). Every retained cost is \(o(x/\log x)\), by (2) and \(w=(H/x)L^6\). In particular \(|A|\gg_\epsilon H/\log w\).

Take distinct \(a,b\in A\). Erase the old rows meeting at least one of them and give those primes residues avoiding both. Only primes exceeding \(w\) are erased. Every originally covered site outside the marked pair that can be lost lies in their erased rows, so there are at most \(C(a)+C(b)=o(x/\log x)\) repairs. For each repair site \(e\), at most two primes greater than \(u\) divide each of the nonzero differences \(e-a,e-b\) for large \(x\) (in fact at most one as \(H=o(u^2)\)). One may therefore cover every repair site by a distinct prime in \((u,x]\) avoiding both marks. Other primes avoid the two marks; parity is compatible because both survived the row at two. The assignment has exactly these two marked sites uncovered in \([1,H]\). Consequently every positive difference of two elements of \(A\) occurs as a periodic primorial unit gap at cutoff \(x\). The unique seam gap has size two, and size two also occurs internally for \(x\ge5\), as proved in the companion note.

Brunel constructed a rich set of cheap sites at the actual extremal scale, with every sufficiently small subset separately realizable as the exact holes. We use the simpler whole-row charge at a strict subquadratic scale to get density comparable to \(1/\log w\), and control the *number of distinct differences* below. [Brunel, single rich set and the corresponding deletion argument](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/couverture_par_echelles_687.tex#L9498-L9523)

### Controlling repeated gap lengths

For even \(d\) between 1 and \(H\), a pair \(a,a+d\in U\) avoids two classes modulo each prime through \(w\), merging to a single class precisely at \(p\mid d\). An upper sieve gives, uniformly in this \(d\) and in the initial cover,
\[
 \#\{a\in[1,H]:a,a+d\in U\}
          \ll {H\over(\log w)^2}\, S(d),\qquad
 S(d)=\prod_{\substack{p\mid d\\p>2}}\left(1+{1\over p-2}\right).
\]
For detail, use \(w_0=\min(w,H^{1/10})\) and level \(H^{1/2}\). Then \(\log w_0\gg\log w\) uniformly (\(w\le H\)). One can cap the level at \(w_0^5\) if desired. The dimension-two upper product condition is uniform because the local excluded count is at most two and the prime two excludes just one class for even \(d\). The local density is at most a constant times \(S(d)/(\log w_0)^2\) by the Euler product and Mertens. At each squarefree \(m\) the count has remainder at most \(2^{\omega(m)}\). The summed error at this sieve level, including any fixed constant to the power \(\omega(m)\) in the coefficients, is \(O(H^{1/2}(\log H)^C)\), negligible uniformly. Odd differences do not occur in \(A\).

The singular factor has bounded mean square:
\[
                    \sum_{1\le d\le H}S(d)^2\ll H.
\]
In the positive divisor expansion of \(S(d)^2\), an odd prime \(p\) contributes \(g(p)=(1+1/(p-2))^2-1=O(1/p)\). Summing over multiples gives at most \(H\prod_{p>2}(1+g(p)/p)\), with a convergent product.

Let \(\Delta\) contain the distinct positive differences in \(A\). Since \(|A|\to\infty\), summing the multiplicities and applying Cauchy-Schwarz yields
\[
 {H^2\over(\log w)^2}\ll_\epsilon {|A|\choose2}
  \ll {H\over(\log w)^2}\sum_{d\in\Delta} S(d)
  \ll {H\over(\log w)^2}\sqrt{H|\Delta|}.
\]
Thus \(|\Delta|\gg_\epsilon H\). Every length belongs to the actual gap set, giving the left side of (1). On the right, each listed gap \(d\) is positive and \(d-1\le Y(x)\) by translating the fully covered interior. This proves (1). [Diamond and Halberstam, *A Higher-Dimensional Sieve Method*](https://doi.org/10.1017/CBO9780511542909) · [Ziller on primorial gap lengths](https://arxiv.org/abs/2007.01808)

### Growth consequences for the genuine covering height

For any eventually positive nondecreasing \(F\) with \(F(2x)=O(F(x))\) and \(F(x)=O(x^{2-\eta})\) for some fixed \(\eta>0\),
\[
                             Y=\Theta(F)\ \Longleftrightarrow\ K=\Theta(F).
\]
Use (1) with \(0<\epsilon<\eta\), so \(x^{2-\epsilon}\) eventually exceeds any fixed multiple of \(F(x)\). For the converse upper bound replace \(x\) by \(2x\) after this cap is eliminated. The known divergence of \(Y\) handles bounded additive constants. Neither the best candidate \(F\) nor its upper bound has been determined by this implication.

Unconditionally \(Y\ll x^{2+o(1)}\) by the Jacobsthal upper bound. Taking respectively the lower and upper growth exponents in (1) gives
\[
 \liminf_{x\to\infty}{\log K(x)\over\log x}
     =\liminf_{x\to\infty}{\log Y(x)\over\log x},\qquad
 \limsup_{x\to\infty}{\log K(x)\over\log x}
     =\limsup_{x\to\infty}{\log Y(x)\over\log x}.
\]
Here \(x\mapsto\lfloor x/2\rfloor\) takes every integer value, and its logarithm differs from \(\log x\) by \(O(1)\). Let \(\epsilon\downarrow0\) only after passing to the stated limits. In particular a power improvement for the upper growth of the distinct gap count would transfer with the same power to the covering function.

The same method can use \(u=\lfloor x-2x/L^B\rfloor\) for fixed \(B>3\). Replace \(L^6\) in \(w\) with \(L^{B+6}\) to ensure the mean charge is \(o(x/L^{B+1})\); the effective PNT supplies the short reserve. The subquadratic margin still puts the lower sieve parameter above two. The dyadic monotonicity argument in the exact-holes note gives \(Y(u)=(1-o(1))Y(x)\) away from a density-zero set. In particular for density-one cutoffs that also satisfy \(Y(x)\le x^{2-\epsilon}\) the number of distinct realized lengths is \(\gg_\epsilon Y(x)\). The qualification about the height is essential to the constant in this deduction. The thinning, pair sieve, singular mean-square and quantitative cap were independently reviewed.
