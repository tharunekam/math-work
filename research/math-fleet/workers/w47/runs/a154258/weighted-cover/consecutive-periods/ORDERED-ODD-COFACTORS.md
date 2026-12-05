# Assigning the largest odd prime coordinate last

For a positive normalized Fibonacci period \(d=d_p=T_p/\gcd(T_p,6)\), allow every purely dyadic \(d\). Otherwise take the largest **odd prime divisor** \(q\) of \(d\), put \(Q=q^{v_q(d)}\) and \(M=d/Q\), and write \(x=\log_2 Q\). Permit either of the following:
\[
 \begin{array}{ll}
 M\text{ a power of two},&
 M\le\max\!\left(2,Q^{1/3}/[1024(1+\log_2 x)^2]\right),\\
 M\text{ any positive integer},&
 M\le\max\!\left(2,Q^{1/6}/[256(1+\log_2 x)]\right).
 \end{array}
\]
Every finite family of characteristics satisfying these alternatives leaves a positive proportion of admissible index pairs on each input parity, for every forbidden residue assignment. In the second alternative \(M\) may have arbitrarily many distinct prime factors from the earlier coordinates. There is no restriction on the number of characteristics, the number of different periods, or the number of different odd primes in their joint period.

## Conditional counting

Fix the mod-three cells and the complete binary coordinates of the even indices \(s=2i,t=2k\) for the finite family. The first alternative is established in BINARY-ODD-ENVELOPE.md. For every individual \(q\), it leaves more than \(1/2000\) of the fixed conditional grid. Consider an additional characteristic at the second alternative, with \(M\ge3\). Once all variables for odd primes less than \(q\) have been fixed, its two Binet variables run independently over cosets of size \(Q\) as the \(q\)-adic coordinates vary. For \(q=3\), only the higher ternary digits vary, since the lowest digit was fixed at the outset. The actual period is \(D=hMQ\) for some \(h\in\{1,2,3,6\}\): this follows from \(h=\gcd(T_p,6)\). Conversely \(Q\) is exactly the \(q\)-part of the remaining variable orders, since \(q\ge5\) or one ternary digit has already been fixed. The characteristic-dependent curve may vary with the earlier digits; the no-multiplicative-component estimate is uniform in such coset translations and in the forbidden residue. It bounds each prescribed hit mass by \(\max(10Q^{-4/3},48/p)\). The exceptional characteristic 5 was already covered by the first alternative.

Set \(b=Q^{1/6}/[256(1+\log_2 x)]\). Only \(M\le b\) needs attention. As \(b\ge3\), one has \(Q^{1/6}\ge768\), hence \(x>54\). For each candidate order \(D\), the product of its distinct characteristics divides \(F_D<2^D\). Any such characteristic is at least \(D/2-1\ge Q\), by the split and nonsplit order restrictions. Thus there are at most \(D/x\) of them. Overcount with all four \(h\) and all integers \(3\le M\le b\), even when they fail the largest-prime condition. Since \(\sum h=12,\ \sum_{M\le b}M\le b^2\), the total geometric charge after assigning \(10Q^{-4/3}\) to each prime is at most
\[
 120 b^2/(Q^{1/3}x)=120/[256^2 x(1+\log_2 x)^2].
\]
For each \(q\), the admissible \(x=j\log_2q\) have spacing \(>3/2\). The decreasing integral estimate bounds the sum of \(1/[x(1+\log_2x)^2]\) by \(1/(54\cdot36)+7/90\), using \(1+\log_2 x>6,\ \log2<7/10\).

The further \(48/p\) charge applies only to \(p<6Q^{4/3}\). The \(i\)-th member of the one or two residue progressions for exact period \(D\) is at least \(iD/4\); this includes the even orders not divisible by four, which have only the split progression. Harmonic summation in each family, then \(\sum_{h\mid6}1/h=2,\ \sum_{M\le b}1/M\le1+\log b\), bounds the extra characteristic-dependent cost by
\[
 384(3+(4/3)\log Q)(1+\log b)/Q\le384/\sqrt Q .
\]
For the inequality, \(u=\log Q>54\log2>36\), \(b\le Q\), and \(4u^2\le e^{u/2}\) there by monotonicity after the lower endpoint. Sum over \(Q=q^j\) with \(Q>2^{54}\): this costs at most \(1152/2^{27}\) per \(q\). Combining the two charges gives
\[
 \frac{120}{256^2}\left(\frac1{54\cdot36}+\frac7{90}\right)
 +\frac{1152}{2^{27}}<\frac1{6000}.
\]
Every \(q\)-coordinate therefore leaves more than \(1/3000\) of its values after **each possible** assignment of smaller-variable digits.

Now visit the finitely many odd primes in increasing order. When visiting \(q\), enforce every characteristic whose largest normalized odd prime is \(q\). Each of these tests depends only on the current digits and previously chosen ones. The conditional fraction just proved works regardless of all preceding values. By repeated counting the resulting survival is at least \(3000^{-r}\), where \(r\) is the number of odd prime coordinates. Multiply by the positive dyadic survival average over the eligible phase cells. This sequential use of conditional bounds permits overlapping sets of smaller primes in different normalized periods.

## Pointwise consequence

Fix \(H\to\infty,\ H\le n/2\); set \(L=\log_\phi H\) and \(K=\lfloor c\log L\rfloor,\ 0<c<1\). There are \(L^{2-o(1)}\) distinct admissible odd residuals \(n-o(H)\) avoiding every characteristic of the allowed shapes with largest odd prime power \(Q\le K\), together with the dyadic normalized periods up to the largest power of two at most \(K\). Indeed all prime powers in \(M\) are \(\le K\) when \(K\) is sufficiently large, so the common period divides \(6\operatorname{lcm}(1,\ldots,K)=L^{c+o(1)}\). Multiply the successive positive bounds and use the two separate wide index intervals from PRIME-POWER-POINTWISE.md. Their distinct shifts are \(o(H)\). The crude loss \(3000^{-\pi(K)}\) already gives the stated exponent. The large-\(q\) extra costs are \(O(1/[(\log q)(\log\log q)])\) by starting the same decreasing integral at \(\log_2q\), and \(O((\log q)^2/q)\) for the characteristic term. Together with the sharper binary proof this improves the loss to \(\exp(-O(K/[(\log K)^2\log\log K]))\).

The set of allowed shapes need not contain every divisor of one of its members. To obtain an exact integer modulus, for each admitted normalized order \(d\) let \(G_D=\gcd(F_D,F_{D+1}-1)\), \(X=G_{6d}\), \(Y=\prod_{\ell\mid d,\ \ell\ \mathrm{prime}}G_{6d/\ell}\), and \(W_d=X/\gcd(X,Y^X)\). Its primes are exactly those with normalized period \(d\), since \(p\mid G_{6e}\) is equivalent to \(d_p\mid e\). Take the lcm of these \(W_d\) and the already established \(\mathcal H_*(K)\) with its individual prime-power filtering from BINARY-ODD-ENVELOPE.md. Every selected residual is coprime to this explicit modulus. Its logarithm is
\[
 \asymp K^{7/3}/[(\log K)(\log\log K)^2].
\]
The lower bound follows from \(\mathcal H_*(K)\). For the upper bound sum \(\log G_{6MQ}\ll MQ\) over the allowed cofactor choices. At each \(Q\), the total of the permitted binary cofactors is \(O(1+Q^{1/3}/(1+\log_2\log_2Q)^2)\) by geometric summation, and the generic integer cofactors have sum \(O(1+b^2)\), of the same order. The count of prime powers \(Q\le K\) is \(O(K/\log K)\), yielding the claimed upper bound. These arguments concern local obstructions and coprimality of residuals; the unrestricted assertion that every \(n>4\) has a representation with a prime residual remains open.
