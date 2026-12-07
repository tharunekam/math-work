# Independent audit of the smallest-prime (4,2) remainder

**Verdict.** The frozen manuscript proves all its stated bounds for $n=q^9p^4r^2$ with $q<p<r$ and odd $k\ge3$. The supplied finite certificate completely excludes $q<1024$. For larger $q$ both necessary alternatives remain open. I found no mathematical gap. The matter of terminology in the finite count is recorded below. [Audited manuscript](../mccranie-euler-exponent/smallest-four-two-remainder.md) · [Frozen finite verifier](../mccranie-euler-exponent/verify_smallest_four_two_small_q.py)

## Uniform inequalities

I use the manuscript’s $N,h,A,B,\ell,d,g,R$. The previously audited pair-gap theorem gives $\ell>0$, and the Euler identity gives $g>0$. In $g\sigma(q^9)=Np^4r^2+(k-1)q$, the lower powers contribute more than $(k-1)q$ because $g\ge1$ and $q^2>(k-1)q$. Hence $gq^9<Np^4r^2$. Bounding the ordinary finite geometric sums strictly by the infinite sums gives $d>0$. The identity $\ell r=A(p-1)-d$ gives $r<Ap/\ell$ and $hp=A+\ell<2A$. The original equation gives $1+1/k<\sigma(n)/n<[q/(q-1)]^3<1+4/(q-1)$, whence $A>(q-1)^2/4>q^2/5$ for $q\ge13$.

- **Initial alternatives.** Expansion gives $d=Br/p^4+R$ with $0<R<q^2p/r^2+pr/q^8$. Positivity also follows directly because $(p-1)(r-1)>q^2>B$. The last summand is below $4/q^2$. If both $r\le p^4/(3q^2)$ and $r^2\ge3q^2p$, then $d<2/3+4/q^2<1$. In the first surviving alternative, $r>p^4/(3q^2)$ and $r<q^2p$ give $p^3<3q^4$. In the second, $r^2<3q^2p$ gives $g/p^3<3p^2/q^6<12/q^2<1/10$. The positive integer $J$ satisfies $Jp^4=B(r^2+r+1)+g(p-1)$, so $9/10<(5/4)q^2r^2/p^4$. This gives $p^4<2q^2r^2<6q^4p$. Both branches therefore satisfy $p^3<6q^4$.
- **Product bound.** Suppose $q\ge1024$ and $pr\ge4q^4$. Then $p>2q$, and $r/p\ge4q^4/p^2>q^{4/3}>100$. This gives $hp<(101/100)q^2$, $R<5/q^2<1/100$, $r>(99/100)p^4/q^2$ and $p^3<(100/99)q^4$. Both $h/p$ and $h\ell/p$ are below $101/400$, using $hp/p^2$ for the former and $hpA/(pr)$ for the latter. In the exact expression for $E=h^2-(p+2)\ell d$, the positive part $h^2-V$ lies between $(9/10)h\ell/p$ and $3(h/p)^2+(11/5)h\ell/p$. For the lower bound the scaled factor $(p-1)^2(p+2)/p^3=1-3/p^2+2/p^3>9/10$ suffices; the upper uses $(p-1)(p+2)/p^2<11/10$. The magnitude of the negative remainder divided by $h\ell/p$ is below
$$
(6/16)(100/99)^2+6(100/99)^{5/3}q^{-4/3}<9/10.
$$
The first term uses $r\ge4q^4/p$ and $h>q^2/(5p)$; the second uses $r<q^2p$ and the same lower bound for $h$. This makes $E>0$. For the other side, $d<q^4/p^3+1$ bounds the extra positive term $Bd(p+2)/p^4$ by $(6/5)(1/64+1/(8q))$. Adding the upper bound on $h^2-V$ gives $E<1$. Integrality rules out the assumed product.
- **Remainder size.** If $g\ge r$, then $r>q^8/p^4$, so $q^2p/r^2<p^9/q^{14}<216/q^2$, yielding $R<220/q^2<1/2$. This implies $r>p^4/(2q^2)$. The two lower bounds for $r$ and the product bound give $p^3>q^4/4$ and $p^5<8q^6$. Raising to powers five and three gives $q^2<4^5 8^3=524288<1024^2$. Thus $g/r<1$. In the small-$r^2$ branch the quantitative bound is $\sqrt3\,6^{3/2}/q<26/q<18q^{-2/5}$. In the other branch $p^5<12q^6$, giving $g/r<4\cdot12^{3/5}q^{-2/5}<18q^{-2/5}$.

## Exact finite coverage and both Euclidean divisions

For $13\le q<1024$ the first inequalities already give $p^3<6q^4$, without invoking the later large-$q$ argument. The verifier sieves through 20000; its cube is greater than $6\cdot1024^4$. It enumerates every admissible prime $q\equiv1\pmod{12}$ and every odd $3\le k<q$, for which $h=q-k-1\ge1$. For prime $p$, the lower index skips all primes at most $\max(q,\lfloor A/h\rfloor)$; the exclusive upper index is the first prime at least $\lceil2A/h\rceil$. Thus both strict inequalities $p>A/h$ and $p<2A/h$ hold with the correct treatment of integer endpoints. The cube bound permits an early break because the primes are increasing.

For each triple, $R_0=Np^4q^9$, $W=kF\sigma(q^9)$ and $L_0=R_0-W$. Every solution satisfies $L_0r^2=W(r+1)-(k-1)>0$. Set $\delta=L_0r-W=(W-k+1)/r$. We have $0<\delta<W/r<L_0$, proving
$$
r-1<W/L_0<r<R_0/L_0<r+1.
$$
The single candidate $r=R_0\mathbin{//}L_0$ is therefore exhaustive. Requiring $r>p$ and $r$ odd can remove no solution. The script omits a primality test on $r$, so the reported 535,282 equations include the prime-power polynomial evaluated at composite bases. This enlarges the check and does not weaken the exclusion. One rerun of the frozen script gave 1,073,883 triples, 535,282 tests and zero equalities. No additional parameter sweep was performed.

For surviving $q$, the independent denominator $L=Q-P=\ell(p^3+p^2+p+1)+h>0$ satisfies $G=Q-Lr>0$ by $Gr^2=P+g(r-1)$. Also $G(r+1)=L+g<L+r\le L(r+1)$, so $0<G<L$. Hence $r=\lfloor Q/L\rfloor$ and $G=Q\bmod L$. In addition
$$
0<G-P/r^2=g(r-1)/r^2<\min(1,18q^{-2/5}).
$$
In particular $P/r^2$ is nonintegral and $G=\lceil P/r^2\rceil$. The converse Euler test at prime inputs is exact because its residual equals $q$ times the original equation’s residual.

## Separation at the square of the Euler prime

In the branch $r>p^4/(3q^2)$, supposing $r\le q^2$ gives $r>q^2/3$. The two proper divisors $n/p,n/q$ imply $k<pq/(p+q)$. Thus $Br/p^4<q^4/[p^3(p+q)]<1/2$. Also $R<9p/q^2+4/q^2<18q^{-2/3}+4/q^2<1/2$ for $q\ge1024$, by $p^3<6q^4$. This contradicts the positive integer $d=Br/p^4+R$. Here necessarily $r>q^2$ and $p^5<12q^6$. With $u=p-N>0$, we have $uq=N(p-1)+\ell$ and $\ell r<Nq(p-1)<uq^2$. Hence $0<\ell/u<1$. Since $\ell=uh-kN$, this implies $h-1<kN/u<h$, proving the stated floor formula for $q$.

In the branch $r^2<3q^2p$, $p^3<6q^4$ gives $r^2<3\cdot6^{1/3}q^{10/3}<q^4$, so $r<q^2$. The Euler bound gives $q^8<p^4r^2<3q^2p^5$, whence $p^5>q^6/3$. The first branch and second branch therefore cannot overlap for any surviving parameters. The proof supplies no terminal contradiction in either branch.

The accompanying script expands eight polynomial identities exactly and checks the stated numerical margins without parameter enumeration. [Independent algebra checks](check_identities.py)

Audited manuscript SHA-256: `ea253df15c6c6ccb30d8059e75d59c53645e40c25bcd10928ef88a61cf92ca61`. Frozen finite verifier SHA-256: `a81078d673a1d5044fe8249a3da0787f58d3c867a36fb4afe15aaa951aa892a5`.
