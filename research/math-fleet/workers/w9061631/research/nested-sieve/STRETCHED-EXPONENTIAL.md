# A stretched-exponential bound for the registered common-divisor survivors

Let `H(n)` be exactly the common-divisor condition occurring among the hypotheses of the canonical Sierpiński R2 second child. For all positive integers `u,d` with `d | un+1`, it requires both `5u ∤ d+1` and `5u ∤ n+d`. The canonical input is [reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.lean](https://github.com/lefttosolve2/open-math-agents/blob/6b5c4e877143714912d1cee0a861d330ae266d66/reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.lean), Git blob `2150a04f5e8de94335121fa6b1e97b2f2e2515d3`.

**Theorem.** There exist absolute constants $c>0$, $C>0$ and $X_0$ such that for all $X\ge X_0$,
\[
  \#\{1\le n\le X:H(n)\}\le C X\exp(-c\sqrt{\log X}).
\]
The same bound holds if only the restriction $5u\nmid d+1$ is imposed. It applies in particular to primes meeting the full list of parent hypotheses. Relative to all primes up to $X$, the proportion is $O(\exp(-c'\sqrt{\log X}))$ for a possibly smaller absolute $c'>0$.

## Two forbidden residues

Fix a prime $\ell$ with $5s\mid\ell+1$, and put $v=(\ell+1)/(5s)$. If $n\equiv -s^{-1}\pmod\ell$, then $\ell\mid sn+1$ and $5s\mid\ell+1$. This contradicts the common-divisor condition with the witness $(u,d)=(s,\ell)$. If instead $n\equiv-5s\pmod\ell$, then $vn+1\equiv1-5sv=-\ell\equiv0\pmod\ell$. Since $5v\mid\ell+1$, the witness is $(v,\ell)$.

Let $S=\lfloor z^{1/8}\rfloor$, and restrict to primes $\sqrt z<\ell\le z$. For sufficiently large $z$, $5S^2<\ell$. Within each type the residues for different $s\le S$ are distinct, since $s,t$ and $5s,5t$ respectively are distinct numbers between zero and $\ell$. Between the two types a collision requires $\ell\mid 5st-1$, although $0<5st-1<\ell$. Consequently the number of distinct forbidden residues at $\ell$ is exactly
\[
  \omega_\ell=2\#\{1\le s\le S:5s\mid\ell+1\}.
\]

## The reciprocal mass

Write $y=\sqrt z$. For every $t\in[y,z]$ the moduli $5s$, $s\le S$, lie within the range $t^{1/2}/(\log t)^B$ of the Bombieri–Vinogradov theorem, for any fixed $B$ and sufficiently large $z$. The residue $-1$ is invertible. The prime-counting form of the theorem, followed by partial summation on $[y,z]$, gives
\[
  \sum_{s\le S}\sum_{y<\ell\le z,\ \ell\equiv-1\bmod 5s}\frac1\ell
   = (\log 2)\sum_{s\le S}\frac1{\varphi(5s)}+o(1).
\]
Indeed, if $E(t,q)=\pi(t;q,-1)-\mathrm{Li}(t)/\varphi(q)$, the total error is bounded by the two endpoint sums of $|E(t,q)|/t$ and the integral of $\sum_{s\le S}|E(t,5s)|/t^2$. Choosing exponent 4 in Bombieri–Vinogradov bounds it by $O((\log y)^{-3})$. The main integral is $\int_y^z dt/(t\log t)=\log 2$.

It follows, using $\varphi(5s)\le5s$, that
\[
 \sum_{y<\ell\le z}\frac{\omega_\ell}{\ell}
 \ge (\tfrac{\log 2}{20}+o(1))\log z.
\]
Select primes successively until the partial sum $\lambda$ first reaches $(\log z)/40$. Each summand is at most $2S/y<1$, so $\lambda\in[(\log z)/40,(\log z)/40+1]$.

## Truncating inclusion–exclusion

Let $h$ be the smallest even integer at least $10\lambda$. For an intersection corresponding to $j\le h$ selected primes, write $d$ for their product and $W_d$ for the product of their forbidden residue counts. The Chinese remainder theorem gives exactly $W_d$ classes modulo $d$. Their count in $[1,X]$ equals $X W_d/d+O(W_d)$.

Even Bonferroni bounds the survivor count above by the signed sum of these terms. The total absolute error is at most
\[
  \sum_{j\le h}{\lfloor z\rfloor\choose j}(2S)^j
     \le (1+2S z)^h=\exp(O((\log z)^2)).
\]
The normalized main sum differs from $\prod_\ell(1-\omega_\ell/\ell)$ by at most $\sum_{j>h}\lambda^j/j!$, using the elementary-symmetric-function bound. Since $h\ge10\lambda$, the first omitted term is at most $(e/10)^{h+1}$ and the remaining successive ratio is at most $1/10$. This tail is $O(e^{-2\lambda})$. The product itself is at most $e^{-\lambda}$. Thus the total is at most
\[
 X\,O(e^{-\lambda})+\exp(O((\log z)^2)).
\]
Set $z=\exp(\eta\sqrt{\log X})$, with an absolute $\eta>0$ sufficiently small to make the last term at most $X^{1/2}$. This proves the theorem. Every positive logarithmic saving follows at once.

## Scope and references

The argument quantitatively bounds the integers avoiding one *specific registered witness mechanism*. It uses the original universal multiplier hypothesis for both composites and primes. Proving that this residual set is empty would require more. For exceptions to the three-unit-fraction problem itself, Vaughan and Pomerance–Weingartner obtained an exponent $2/3$ by working with a larger family of reductions. Their work also reports an independent computational verification through $10^{18}$ for numerator five. The present argument gives the stated square-root-logarithmic exponent directly for the particular parent's common-divisor predicate. [Pomerance and Weingartner, Theorem 1.3 and Section 6](https://math.dartmouth.edu/~carlp/ESS-ExceptionsV9.pdf)

The only analytic distribution input used above is the classical Bombieri–Vinogradov theorem in its prime-counting form. [Leiden analytic number theory notes, Chapter 11](https://pub.math.leidenuniv.nl/~evertsejh/Chapter%2011.pdf) [Kedlaya, MIT 18.785, Bombieri–Vinogradov](https://kskedlaya.org/18.785/bombieri.pdf)
