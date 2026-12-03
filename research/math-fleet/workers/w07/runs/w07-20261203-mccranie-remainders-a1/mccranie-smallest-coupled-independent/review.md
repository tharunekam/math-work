# Audit of the coupled remainders in the smallest-Euler-prime order

**Verdict.** The [reviewed manuscript](../mccranie-residual-review-20261203/smallest-coupled-remainders.md), SHA-256 `fd4a735858a456be49391d1e314f5ceba942050cb3d752443ad4fa0c0196961c`, proves its stated necessary conditions for $n=q^9p^4r^2$ with odd $k\ge3$ and primes $q<p<r$. The first ceiling requires $r^2<3q^2p$. The cyclotomic and continued-fraction statements and second ceiling apply in both branches. I used the previously audited bounds $q\ge1024$, $q\equiv1\pmod{12}$, $g<r$, $pr<4q^4$, and, in the small-$r$ branch, $p^5>q^6/3$. I did not rerun any bounded prime search.

## Coupled ceiling

Here $B=kq$, $A=(k+1)(q-1)$, $\ell=(q-k-1)p-A$, $d=A(p-1)-\ell r$ and $J=Bp(r^2+r+1)-Ar^2(p-1)$. The identities $J=(r+1)d-\ell$, $Jp^4=B(r^2+r+1)+g(p-1)$ and the displayed expansion of $d$ all hold by direct expansion. Writing $a=Bp/r^2$, $b=Br/p^4$, and $J_0=Br^2/p^4$ gives $aJ_0=B^2/p^3$. The error in $d=a+b+\epsilon$ is positive because $g(p-1)(r-1)>B$, using $g\ge1$ and $r>p>q>k$. Also $0<\epsilon<g/(p^3r)$. With $c=J-J_0>0$, $(g/r)(p/r)<1$ gives $c/J_0<1/r+1/r^2+1/B<1$. Therefore $0<dJ-aJ_0=ac+bJ+\epsilon J$.

I obtain $ac<2q^4/p^4+q^2/p^3<(2\cdot3^{4/5}+1)q^{-4/5}<7q^{-4/5}$. Next $bJ<2q^4r^3/p^8<2\cdot 3^{3/2}q^7/p^{13/2}<2\cdot3^{14/5}q^{-4/5}<54q^{-4/5}$. The last term satisfies $\epsilon J<2q^2gr/p^7<6q^4/p^6<6/q^2<q^{-4/5}$. Their sum is strictly less than $64q^{-4/5}\le1/4$, including the stated lower endpoint $q=1024$. Hence $dJ=\lceil B^2/p^3\rceil$ and the residue of $B^2\bmod p^3$ is strictly above $(1-64q^{-4/5})p^3$. In particular the ratio is nonintegral. [Independent identity and constant checks](check.py)

The integer $s=\gcd(k,q-1)$ divides $A,B,q-k-1,\ell,d,J$. Modulo 4 both factors reduce to their $B$ terms, so $dJ\equiv3\pmod4$. When $3\mid k$, $3\mid s$ and $dJ/s^2\equiv3\pmod4$. When $3\nmid k$, the original equation gives $\sigma(p^4)\sigma(r^2)\equiv2\pmod3$, requiring $r\equiv-1$ and $p\equiv1$. Then $dJ\equiv 2\pmod3$. In this branch $s^2\equiv1\pmod{12}$, so the article’s lower bounds $3s^2$ and $11s^2$, respectively, follow. With $dJ\ge11$, strict error below $1/4$ yields $p^3<4B^2/43$.

## Independent small-modulus strengthening

Using these smallest-order $d,J$ definitions, I independently evaluated the **original hyperperfect equation** modulo $9,16,5,11$ on every admissible residue quadruple. Each base is a unit for these moduli because $q\ge1024$ and $q<p<r$. On $k$ the checker imposes its odd parity and divisibility or indivisibility by 3 exactly when visible in the modulus. It imposes $q\equiv1\pmod{\gcd(12,m)}$. For every positive integer product it tests every ordered pair of positive factors against the four sets separately.

| Branch | Allowed residue-pair counts mod $9,16,5,11$ | First surviving product | Surviving $(d,J)$ at that product |
|---|---|---:|---|
| $3\mid k$ | 9, 16, 16, 118 | 99 | $(33,3)$ |
| $3\nmid k$ | 6, 16, 16, 118 | 35 | $(1,35)$ |

This certifies $p^3<4B^2/139$ throughout the small-$r$ branch, and $p^3<4B^2/395$ if $3\mid k$. Passing four independent moduli does not establish an exact solution at either displayed product. These checks use neither the definitions nor the conclusions for the different middle-order product $gG$. [Independent residue certificate](residues.py) · [Output](residues.log)

## Cyclotomic and approximation statements

We have $S=\sigma(q^9)=(q+1)C_+C_-$ with $C_\pm=\Phi_{5}(\pm q)$ odd. If a prime divided both $n$ and $\sigma(n)$ the original equation would force it to divide $k-1$, whereas it exceeds $k$. Hence $m=p^2r$ is a unit modulo $S$, as is $q$. From $gS=Nm^2+(k-1)q$ and $\gcd(N,k-1)=2$, every odd prime divisor of $S$ is coprime to both $N$ and $k-1$. Modulo $C_+$ the unit $q=(q^3)^2$; modulo $C_-$ the unit $-q=((-q)^3)^2$. Substituting into $(Nm)^2\equiv-(k^2-1)q$ gives the stated unit-square requirements with the indicated opposite signs.

For $u=g(q+1)/2$, $w=N/2$, write $\alpha^2=u/w>1$. The cited earlier nonsquare result applies at exponent 9. The expansion $64H-C^2=40q^2+55$ gives
$$
(8m)^2-\alpha^2 C^2=\alpha^2(40q^2+55)-64(w-1)q/w.
$$
The right side exceeds $30\alpha^2q^2$ for $q\ge13$, and is strictly below $\alpha^2(40q^2+55)<\alpha^2 C^2$. In particular $\alpha<8m/C<2\alpha$. Dividing by the sum of square roots gives $0<m-\alpha C/8<\alpha(40q^2+55)/(16C)$. For the next bound, $16C-3q^2(40q^2+55)=8q^4-101q^2+48>0$ for $q\ge13$. Since $(q+1)/N<5$ and $g<4q^3$, $\alpha/(3q^2)<1$ for $q\ge1024$. This proves the second, strict ceiling on $m$.

As $C$ is odd the reduced denominator of $8m/C$ is $C/D$, where $D=\gcd(C,m)$. Multiplying its approximation error by this denominator squared yields the displayed expression and lower bound $10\alpha q^2/D^2$. At $D=1$ that contradicts the necessary error bound for an ordinary simple continued-fraction convergent, including a convergent of denominator 1. If $D>1$ then $D\ge p>q$; the proof draws no universal continued-fraction exclusion there. The original integer equality remains unresolved.
