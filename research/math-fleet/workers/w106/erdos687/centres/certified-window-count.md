# How many intervals can the smooth displacement certificate reach?

Let \(P=\prod_{p\le x}p\), fix \(C>0\), and let \(2\le H\le x^C\) be an integer. Count starts of windows of \(H\) consecutive integers modulo \(P\). Consider the following precise certificate, allowing the centre, omitted primes, and multiplier set to depend on each window.

* Choose an integer centre \(c\) in the window. Set \(K=P/\gcd(P,c)\), choose any subset \(F\) of its prime factors and set \(d=K/\prod_{p\in F}p\).
* Choose a nonempty set \(T\) of distinct nonzero signed integers all of whose prime factors in absolute value divide \(d\). Require every \(c+dt\), \(t\in T\), to belong to the same window.
* For \(p\in F\), put \(M_p=\max_a\#\{t\in T:t\equiv a\pmod p\}\). Certify the window when \(\sum_{p\in F} M_p<|T|\). The counting lemma in `README.md` then gives at least one integer coprime to \(P\) in that window.

**Proposition.** For every \(\delta>0\) and all sufficiently large \(x\) (depending on \(C,\delta\)), at most \(\exp(x^\delta)\) starts modulo \(P\) admit this certificate. In particular their proportion is at most \(\exp(-x+o(x))\). This holds for an unrestricted number of omitted primes and with either sign of the displacements.

**Proof.** Since both \(c\) and the candidate sites belong to the window, \(1\le d\le H\) and \(|t|\le H\). Write \(r=\omega(d)\). The product of \(r\) distinct primes is at least \((r+1)!\), so \(r=o(\log x)\) uniformly over \(d\le x^C\). For any fixed \(s>0\), if \(A_d(H)\) is the number of positive integers up to \(H\) supported on the primes dividing \(d\), then

\[
 A_d(H)\le H^s\prod_{p\mid d}(1-p^{-s})^{-1}
 \le x^{Cs}(1-2^{-s})^{-r}=x^{Cs+o(1)}.
\]

Apply this for each fixed \(s>0\) and then let \(s\) decrease. Uniformly in \(d\) and \(H\), \(|T|\le 2A_d(H)=x^{o(1)}\) in the upper-bound sense. Each \(M_p\ge1\), because \(T\) is nonempty. Thus \(|F|<|T|\), and

\[
 \log K =\log d+\sum_{p\in F}\log p
 \le C\log x+|T|\log x\le x^{o(1)}.
\]

For every \(K\mid P\), exactly \(\varphi(K)\) centre residues modulo \(P\) have \(P/\gcd(P,c)=K\). They are the residues \((P/K)a\) with \(a\) a unit modulo \(K\), including the unique class for \(K=1\). If all feasible \(K\le B\), the number of eligible centres is therefore at most \(\sum_{1\le k\le B}k\le (B+1)^2\). Each centre occurs in only \(H\) starts modulo \(P\) once \(H<P\). Given \(\delta>0\), choose \(B=\exp(x^{\delta/2})\) for large \(x\); then \(H(B+1)^2\le\exp(x^\delta)\). Finally \(\log P=\vartheta(x)=x+o(x)\) by the prime number theorem, which gives the asserted proportion. ∎

**The number of available smooth multipliers.** There is also a sharp bound on the underlying positive multiplier count. Define

\[
 A(H)=\max_{1\le d\le H}\#\{t\ge1:dt\le H,\ p\mid t\Longrightarrow p\mid d\text{ for every prime }p\}.
\]

Then \(\log A(H)=(\log 2+o(1))\log H/\log\log H\). For the upper bound put \(L=\log H\) and \(y=L/(\log L)^3\). There are at most \((1+L/\log2)^y\) choices for all exponents on primes at most \(y\), contributing \(o(L/\log L)\) to the logarithm. Let \(k\) be the number of primes above \(y\) dividing \(d\), and put \(M=\lfloor L/\log y\rfloor\). The large-prime exponents \(e_p=v_p(t)\) satisfy \(\sum(1+e_p)\le M\), since \(dt\le H\). There are \(\binom{M}{k}\le2^M\) possible vectors, including the sole vector when \(k=0\). This gives the upper constant \(\log 2\).

For the reverse bound use \(y=L\), \(M=\lfloor L/\log L\rfloor\), and take \(d\) as the product of \(k=\lfloor M/2\rfloor\) distinct primes at most \(L\), which exist for large \(H\) by the prime number theorem. Each nonnegative vector satisfying \(\sum e_p\le M-k\) yields a distinct \(t\), with \(dt\le L^M\le H\). Thus \(A(H)\ge\binom{M}{k}\ge 2^M/(M+1)\). For the original window use \(H-1\) in place of \(H\). Sharpness here concerns the supply of candidate multipliers before the tests at the omitted primes.

**Sharp count of certifiable starts.** Write \(N(x,H)\) for the number of starts just counted. For each fixed \(C>0\) and \(H=\lfloor x^C\rfloor\),

\[
 \log\log N(x,H)=(C\log 2+o(1))\frac{\log x}{\log\log x}.
\]

Indeed \(|F|<|T|\le2A(H)\). Thus every eligible centre has \(\log K\le\log H+2A(H)\log x\). The preceding totient count gives \(\log N\le 3\log H+4A(H)\log x+O(1)\). Taking one more logarithm and applying the formula for \(A(H)\) gives the required upper bound.

For the lower bound put \(L=\log(H-1)\) and use the above construction with \(k=\lfloor M/2\rfloor\). Its squarefree \(d\) uses only primes at most \(L\); take the full set \(T\) of \(B=\binom{M}{k}\) positive multipliers. All the positive differences \(|t-t'|\) are below \(H\). Each has at most \(2\log H/\log x\) distinct prime factors above \(\sqrt x\), by multiplying them. Consequently the number of primes in \((\sqrt x,x]\) dividing any difference is \(O_C(B^2)=x^{o(1)}\). In that prime range there are \((1+o(1))x/\log x\) primes, and all exceed \(L\) eventually. Select any \(B-1\) of the remaining primes to make \(F\). Every \(p\in F\) sees all multipliers in distinct residues. Thus \(\sum M_p=B-1<B\). Since \(K=d\prod_{p\in F}p\) divides \(P\), there are exactly \(\varphi(K)\) residues of centres realizing this reduced denominator. Take each such centre as the left endpoint. Its candidates lie in the window because \(dt\le H-1\). All these starts are distinct modulo \(P\), giving \(N\ge\varphi(K)\ge(\sqrt x-1)^{B-1}\). Since \(\log B=(\log2+o(1))L/\log L\), this matches the upper bound.

The result limits the worst-class estimate \(\sum M_p\) with these smooth multipliers. Looking at the *actual* excluded residue of each omitted prime can give zero exclusions for some primes. Such a test, estimates of intersections of the excluded classes, multiple interacting centres, or multipliers with other prime supports require separate analysis. The proposition makes no assertion about the frequency of actual gaps. It explains why even adaptive use of this particular certificate cannot prove the all-interval estimate in Erdős 687(iii).
