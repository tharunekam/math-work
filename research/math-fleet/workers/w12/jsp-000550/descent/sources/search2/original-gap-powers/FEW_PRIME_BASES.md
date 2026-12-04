# Uniform heights when a separation has few distinct prime divisors

Fix a positive integer \(t\). There is an effectively computable constant \(C_t\) such that, for **every** \(k>t\), a disjoint pair satisfying \(M(m,k)\mid M(n,k)\) and
\[
        \omega(m-n)\le t\quad\hbox{or}\quad
        \omega(m+n+k+1)\le t
\]
has \(m\le\exp(C_t k^2)\). Here \(\omega\) counts distinct prime bases. For \(t=1\) the companion note gives the sharper explicit bound \((k+1)e^{2.07766k}\). For \(t=2\) the new result applies to all semiprime separations and to arbitrary exponents on two prime bases. It gives a finite search range for each such specified length; no search up to the resulting general bounds is asserted.

Retain the notations \(a,b,\Delta,H\) from the companion proof and put \(\alpha=(b/a)^{1/k}\), \(d=[\mathbb Q(\alpha):\mathbb Q]\). We will use only \(1\le a<b\le e^{1.03883k}/k\), the additional divisibility \(b\mid\lambda_k/k\) for the small-degree case, and the exact product equation. Constants denoted by \(O_t\) below are effective. The matrix construction and bounds explain how to obtain them without an ineffective finiteness theorem.

## A contact bound with uniform dependence on \(k\)

First suppose \(d>t\). Put
\[
    h=t(t-1)/2+1,\qquad s=th+1 .
\]
Always \(h\ge t\). In each of the straight and reflected matchings choose any paired offsets \(i,j\), so \(j=i\) or \(j=k+1-i\). Use variables \(u=X+i,\ v=Y+j\) centered at the corresponding grid node. The space of polynomials of total degree at most \(h\) and \(v\)-degree at most \(t\) has
\[
                 (t+1)(h+1)-t(t+1)/2=s+1
\]
monomials. We construct a nonzero integer polynomial \(G(u,v)\) in this space and a multiplier \(U(u,v)\) of total degree at most \(s-2\).

Write \(\lambda=\lambda_k,\ C_i=P'_k(-i)\). The truncated polynomial
\[
       B=\left[\frac{\lambda^s}{C_i}
              \big(aP_k(v-j)-bP_k(u-i)\big)\right]_{<s}
\]
has integral coefficients of magnitude \(\exp(O_t(k))\). Indeed \(P_k(u-i)/C_i=u\prod_{\ell\ne i}(1+u/(\ell-i))\). Through degree \(s-1\), each denominator divides \(\lambda^s\) and each unscaled coefficient has magnitude at most \((k+1)^s\). The same calculation applies to the other branch since \(C_j=\pm C_i\). Use \(\lambda<e^{1.03883k}\) and the bound on \(a,b\).

Equating the coefficients through degree \(s-1\) of \(G-UB\) to zero imposes \(s(s+1)/2\) homogeneous integer equations. Since \(U\) has \(s(s-1)/2\) coefficients, the number of unknowns is one larger than the number of equations. A nonzero integer null vector with coefficients \(\exp(O_t(k))\) follows by taking signed full-rank minors of independent rows and columns with one extra column. The matrix dimensions depend only on \(t\), and Hadamard's bound controls the minors. Such a vector has \(G\ne0\), since the nonzero linear term of \(B\) would otherwise force \(U=0\).

The integral polynomial \(C_iG-U\lambda^s(aP_k(v-j)-bP_k(u-i))\) now has no terms of total degree \(<s\). The factor \(C_i\) here is important: the original untruncated quotient by \(C_i\) can have denominators in degrees at least \(s\). For a prime power \(g\mid n+i,m+j\) evaluation gives
\[
             g^s \mid C_i G(n+i,m+j).
\]
The \(p\)-part of \(|C_i|=(i-1)!(k-i)!\) is at most \(p^{v_p((k-1)!)}\le p^{(k-1)/(p-1)}\le2^{k-1}\). Thus when the evaluated \(G\) is nonzero,
\[
                g^s\le \exp(O_t(k))m^h.                     \tag{1}
\]
This last step uses that \(g\) is a power of one prime.

If \(G(n+i,m+j)=0\), we instead have \(m\le\exp(O_t(k^2))\). To see this, translate \(\widetilde G(X,Y)=G(X+i,Y+j)\). Its coefficient norm is \(\exp(O_t(k))\) and its \(Y\)-degree remains at most \(t\). Its nonzero top homogeneous part gives a nonzero polynomial \(g_0(Z)\) at \((1,Z)\) of degree at most \(t<d\), so \(g_0(\alpha)\ne0\). The number \(a\alpha\) is an algebraic integer since \((a\alpha)^k=a^{k-1}b\). Hence \(a^t g_0(\alpha)\) is integral. Its at most \(k\) conjugates each have magnitude \(\exp(O_t(k))\), since every conjugate of \(\alpha\) has modulus \(\alpha<3\). The nonzero norm gives \(|g_0(\alpha)|\ge\exp(-O_t(k^2))\). The extreme factors of \(P_k(m)/P_k(n)\) give \(|m-\alpha n|\le3k\). For \(n\ge k\), if \(\widetilde G(n,m)=0\), its lower-order terms and the derivative bound for \(g_0\) on \([0,6]\) imply \(|g_0(\alpha)|\le\exp(O_t(k))/n\). For \(n<k\) we already have \(m<6k\). This proves the claimed alternative uniformly.

## Passage from a large separation factor to height

Let \(D\) be either \(\Delta\) or \(H\) with \(\omega(D)\le t\), and choose its largest full prime-power factor \(q\ge D^{1/t}\). The companion diagonal argument furnishes a corresponding matched pair with \(g=\gcd(q,n+i)\mid m+j\) and \(q/g\le|b-(\pm1)^ka|\le2b\). Also \(m<(k+1)bD\) for both choices of \(D\). If \(G\) vanishes, the height bound was just proved. Otherwise (1) and the lower bound \(g\ge D^{1/t}/(2b)\) yield
\[
                   m^{s/t}\le \exp(O_t(k))m^h .
\]
As \(s/t=h+1/t\), this gives \(m\le\exp(O_t(k))\). Taking the larger bound establishes the theorem for \(d>t\). This portion in fact only requires that \(D\) has one prime-power divisor at least \(D^{1/t}\).

## The finitely many smaller radical degrees for fixed \(t\)

If \(d\le t<k\), take any \(p\mid b\). The norm of \(\alpha^k=b/a\) shows \(k\mid d\,v_p(b)\), whereas \(0<v_p(b)\le\log_2 k\) since \(b\mid\lambda_k/k\). Thus \(k\le t\log_2 k\), a finite effective list of \(k\) for each \(t\). Both coefficients have a finite effective range. Furthermore \(r=b/a\) is a proper \(\ell\)-th power for some \(\ell>1\) dividing \(k\). Otherwise \(\gcd(k,\{v_p(r)\}_p)=1\), and the divisibilities \(k\mid d\,v_p(r)\) for every prime would imply \(k\mid d\), impossible.

For completeness, write \(a=A^\ell,b=B^\ell\) with \(A<B\). There is a monic rational polynomial \(V\) of degree \(k/\ell\) such that \(V(z)-P_k(z)^{1/\ell}=E(z)\) is of order \(z^{-j}\) at positive infinity for an integer \(j\ge1\), with nonzero leading coefficient. Use the polynomial part of the Laurent expansion at infinity. The remainder is nonzero since the original polynomial has only simple roots. The identity \(E=(V^\ell-P_k)/\sum_{s=0}^{\ell-1}V^{\ell-1-s}P_k^{s/\ell}\) gives effective two-sided bounds of arbitrarily small relative error about its leading nonzero term. On a product solution, \(AV(m)-BV(n)=AE(m)-BE(n)\) tends to zero with a computable threshold. Its rational denominator is bounded independently of \(m,n\), so it must then vanish. This implies \(E(m)/E(n)=B/A>1\), whereas the ratios on the left approach \(\alpha^{-j}<1\) effectively by \(|m-\alpha n|\le3k\). Thus every parameter pair on the finite list has an effective height bound. Enlarging \(C_t\) over this list finishes the result for all \(k>t\).

This proof does not assume an effective version of Siegel's theorem for the other product solutions. The restriction on the number of distinct prime divisors is what bounds their heights.
