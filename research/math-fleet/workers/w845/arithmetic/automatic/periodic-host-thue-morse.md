# Periodic completions with one free row

For weights \(1,\ldots,9\), write \(F_w(X)=\sum_{j\ge0}\epsilon_{w,j}X^{wj}\) with constant sign \(+1\) and every other sign in \(\{-1,1\}\). A signing is flat if every coefficient of \(\prod_wF_w\) has absolute value at most one. This note treats fixed rational cofactors and then gives a smaller explicit period for one class with a Thue–Morse row.

## An arbitrary host with eight fixed rational rows

Fix eight ultimately periodic rows and a host weight \(w\). Write the fixed cofactor in the form \(A(X)/B(X)\), where \(A,B\) are integer polynomials with \(A(0)=B(0)=1\). A flat choice of the remaining row exists if and only if an ultimately periodic flat choice exists. Any finite initial host word that has an infinite flat completion has an ultimately periodic flat completion with that same initial word.

Indeed, write \(e_n=0\) off multiples of \(w\), \(e_{jw}=\epsilon_{w,j}\), and take \(c_n\in\{-1,0,1\}\) for the output. With zeros at negative indices the exact condition is
\[
             \sum_{i=0}^{\deg B}B_i c_{n-i}
                    =\sum_{i=0}^{\deg A} A_i e_{n-i}
                  \qquad(n\ge0).
\]
This is sufficient because \(B(0)=1\). Before choosing \(e_n,c_n\), retain the phase \(n\bmod w\), the last \(\deg B\) output coefficients, and the host signs at multiples of \(w\) among \(n-\deg A,\ldots,n-1\). These data determine every allowed extension. For \(n>\max(\deg A,\deg B)\) there are at most
\[
        S=w\,3^{\deg B}2^{\lceil\deg A/w\rceil}
\]
states. If a prescribed finite word ends at weighted degree \(t\), begin looking for repetitions at \(m=1+\max(t,\deg A,\deg B)\). A flat prefix through \(m+S-1\) supplies \(S+1\) successive states, including the one after the final coefficient. Two repeat and their intervening transitions can be used indefinitely. The cycle length in weighted degrees is at most \(S\) and is a multiple of \(w\). The converse is immediate. This criterion applies independently of the periods and any initial transients of the eight rows.

## One Thue–Morse modulator and eight periodic blocks

Let \(L\) be any common positive multiple of the nine weights. In row \(w\), choose a Littlewood block of \(L/w\) signs starting with \(+1\), and let \(P_w(X)\) be its weighted polynomial of degree \(L-w\). Write \(P=\prod_wP_w\), so \(\deg P=9L-45\). Repeat eight blocks with positive sign and multiply successive copies in the remaining row by \(t_j=(-1)^{s_2(j)}\), where \(s_2\) counts binary ones. Put \(z=X^L\), \(T(z)=\sum t_jz^j=\prod_{a\ge0}(1-z^{2^a})\). The full product equals \(P(X)T(z)/(1-z)^8\).

Write \(P(X)=\sum_{s=0}^{L-1}X^s p_s(z)\), with \(\deg p_s\le8\). The signing is flat if and only if, for every \(s\),
\[
      p_s(z)=(1-z)^6(h_0+h_1z+h_2z^2),\qquad
      |h_0|,\,|h_0+h_1|,\,|h_1+h_2|,\,|h_2|\le1 .
\]
There are exactly 19 permissible integer triples. For \(h_0,h_2\in\{-1,0,1\}\), the number of available \(h_1\) is \(3-|h_0-h_2|\), which sums to 19.

To prove the classification, put \(Q_k(z)=\prod_{a<k}(1+z+\cdots+z^{2^a-1})\). For any integral \(p\) of degree at most \(k\),
\[
 \frac{p(z)T(z)}{(1-z)^k}=p(z)Q_k(z)\,T(z^{2^k}).
\]
The polynomial on the right has degree at most \(2^k-1\), so the signed translates have disjoint supports. Its coefficient bound is equivalent to flatness. For \(k\ge4\), \(Q_k(1)=2^{k(k-1)/2}>2^k\), forcing \(p(1)=0\) whenever \(pQ_k\) is flat. At \(k=3\) equality in that comparison, with \(p(1)\ne0\), would force \(pQ_3=\pm(1+z+\cdots+z^7)\). But \(Q_3\) has a double root at \(-1\) and the displayed polynomial has only a simple root there. Thus \(p=(1-z)p'\) for all \(k\ge3\). Now \((1-z)Q_k=(1-z^{2^{k-1}})Q_{k-1}\), and the two signed copies of \(p'Q_{k-1}\) have disjoint supports. Continuing to \(k=2\) yields the stated four coefficient bounds since \(Q_2=1+z\).

In particular every success in this Thue–Morse class gives a purely periodic nine-row signing. With \(P=(1-X^L)^6H\), the output becomes
\[
                    H(X)(1+X^L)\,T(X^{4L}).
\]
The degree of \(H(X)(1+X^L)\) is \(4L-45\), strictly below \(4L\). Replace \(T(X^{4L})\) by \(1/(1-X^{4L})\), which preserves the coefficient bound on these disjoint translates. In the special input row this replaces the Thue–Morse modulation by repetitions of \(+,-,-,+\). The other eight rows remain the initially chosen periodic blocks. The same argument permits any signs on successive groups of four blocks that start with a positive group. This result still requires finding nine blocks satisfying the 19-symbol condition for an actual solution.
