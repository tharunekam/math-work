# What a prime-specific argument must control

This exploratory note concerns the remaining odd-prime region. It supplies two exact identities and sufficient conditions, but no unconditional proof of the global conjecture. Write \(X=c_n\), \(t=\pi(X)\), and \(C=[1,X]\setminus T\), where \(T\) is the set of the \(t\) removed primes.

## An exact deletion identity

For a prime \(p\le X\), let \(s_p(j)\) be the base-\(p\) digit sum, let \(W_p=\sum_{\ell<\ell'\in T}v_p(\ell+\ell')\), and define
\[
 A_p(X)=\sum_{j=1}^{X}v_p\binom{2j-1}{j}.
\]
The ratio for the full interval \([1,X]\) against its own superfactorial denominator is the product of these binomial coefficients: the factors with upper endpoint \(j\) have product \((2j-1)!/j!\), while the associated denominator is \((j-1)!\). Therefore \(A_p(X)\ge0\).

Let \(\Delta_p\) be the original full valuation surplus at cutoff \(X\). Deleting the rows incident to every \(\ell\in T\) subtracts \(v_p((X+\ell)!/\ell!)-v_p(2\ell)\) for each \(\ell\), and adds back \(W_p\). Passing from the full denominator to the prefix denominator additionally restores \(\sum_{k=n}^{X-1}v_p(k!)\). Legendre's formula thus gives
\[
 \Delta_p=A_p(X)+W_p+\sum_{\ell\in T}v_p(2\ell)
  -\frac{t(t+1)}{2(p-1)}
  +\frac{\displaystyle\sum_{\ell\in T}\bigl(s_p(X+\ell)-s_p(\ell)\bigr)
             -\displaystyle\sum_{k=n}^{X-1}s_p(k)}
          {p-1}.
\]
Here \(\sum_{k=n}^{X-1}k-tX=-t(t+1)/2\). Each potentially negative digit sum is at most \((p-1)(1+\log_p X)\), so
\[
 \Delta_p\ge A_p(X)+W_p-\frac{t(t+1)}{2(p-1)}-2t(1+\log_p X).
\]
This moves all information about prime pairs into the single nonnegative sum \(W_p\).

For \(p=3\), one effective route would only require moderate bounds on six fixed classes, independently of how many powers of three divide individual pair sums. For example, suppose each unit class modulo nine contains between \(0.9(t-1)/6\) and \(1.1(t-1)/6\) primes up to \(X\), with \(X\ge3\). The two unit classes modulo three then differ in size by at most \(0.1(t-1)\). The prime pairs contributing at \(3\) number at least \(0.2475(t-1)^2\), and those contributing at \(9\) number at least \(3(0.9(t-1)/6)^2=0.0675(t-1)^2\). Hence \(W_3\ge0.315(t-1)^2\). This suffices whenever it exceeds \(t(t+1)/4+2t(1+\log_3X)\). A proof using this route would need a documented explicit starting point for that six-class estimate and a verified finite treatment below it. An ineffective asymptotic by itself does not supply those data.

## A sharp odd-character obstruction

Let \(p\le n-1\) be an odd prime. For each residue \(a\bmod p\) let \(u_a\) count primes of \(T\) in that class, write its ambient occupancy as \(X/p+\varepsilon_a\), and let \(x_a=X/p+\varepsilon_a-u_a\) be its nonprime occupancy. The errors have zero sum and satisfy \(|\varepsilon_a|<1\) and \(\sum_a\varepsilon_a^2\le p/4\). Put \(r=n\bmod p\). With \(P_p,D_p\) the single-modulus counts, centering gives the exact identity
\[
 2(P_p-D_p)=n-x_0-r(1-r/p)+
 \sum_a u_a u_{-a}-t^2/p+E,\qquad
 E=\sum_a\varepsilon_a\varepsilon_{-a}-2\sum_a\varepsilon_a u_{-a}.
\]
Thus \(|E|\le 2t+p/4\). For a multiplicative character \(\chi\bmod p\), set \(S_\chi=\sum_{\ell\in T,\ell\ne p}\chi(\ell)\), and define
\[
 \mathcal E=\sum_{\chi(-1)=-1}|S_\chi|^2
       -\sum_{\substack{\chi(-1)=1\\\chi\ne\chi_0}}|S_\chi|^2 .
\]
Multiplicative orthogonality gives
\[
 \sum_a u_a u_{-a}=1+\frac{(t-1)^2-\mathcal E}{p-1},
\]
where the isolated \(1\) is \(u_0^2\) from the removed prime \(p\). Subtracting \(t^2/p\) simplifies the non-character part to \((t-p)^2/[p(p-1)]\). In particular, a deficit at this modulus forces
\[
 \mathcal E > (p-1)(n-x_0-2t-p/2)+\frac{(t-p)^2}{p}.
\]
Here \(x_0=\lfloor X/p\rfloor-1\). In the unresolved asymptotic region \(p\to\infty,\ p=o(n)\), a failure requires a signed excess of odd-character energy of order at least \((1-o(1))pn+(t-p)^2/p\). When \(p^2>2X\), this is a necessary condition for failure of the full \(p\)-valuation, since every higher-power contribution vanishes. An ordinary prime-count asymptotic without uniform error, and upper bounds that discard the signed even-character term at insufficient precision, do not prove this condition impossible.
