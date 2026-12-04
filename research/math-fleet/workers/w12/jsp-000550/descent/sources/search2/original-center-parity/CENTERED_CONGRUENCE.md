# A square divisor from the common center factor

Let the blocks be $(n,n+k]$ and $(m,m+k]$, where $n\ge0$, $k\ge2$, and $m\ge n+k$. Write $P_k(n)=\prod_{i=1}^k(n+i)$, $M(n,k)=\operatorname{lcm}_{1\le i\le k}(n+i)$, and $b/a=P_k(m)/P_k(n)$ in lowest terms. Set $\lambda_s=\operatorname{lcm}(1,\dots,s)$, $\Delta=m-n$, and $H=m+n+k+1$.

At each prime-power level $p^j$, the defect $P_k(n)/M(n,k)$ has valuation contribution $\max(N_j-1,0)$, where $N_j$ is the count of multiples of $p^j$. For two blocks the difference in these contributions is at most one in absolute value. It is zero when $p^j>k$ or $p^j\mid k$. It also vanishes when $p^j\mid\Delta$ or $p^j\mid H$, since alignment and reversal, respectively, identify the residue classes up to sign. Thus the reduced numerator and denominator of the defect ratio have product dividing
\[
 Q=\frac{\lambda_k}{\operatorname{lcm}(k,\gcd(\lambda_k,\operatorname{lcm}(\Delta,H)))} .
\]
If $M(m,k)\mid M(n,k)$, then $b\mid Q$, since the LCM quotient contributes only nonpositive valuations. If the LCMs are equal, $ab\mid Q$.

For even $k$, take odd doubled centers $X=2n+k+1$, $Y=2m+k+1$, write $g=\gcd(X,Y)$ and $d=\gcd(g,\lambda_{k-1})$. Then
\[
     (g/d)^2\mid b-a,\qquad
     M(m,k)\mid M(n,k)\ \Longrightarrow\ g<\lambda_k .
\]
For odd $k\ge3$, take ordinary centers $x=n+(k+1)/2=gq$, $y=m+(k+1)/2=gr$, with $\gcd(q,r)=1$, and put $h=(k-1)/2$, $d=\gcd(g,\lambda_h)$. Then
\[
         (g/d)^2\mid bq-ar,\qquad
         0<bq-ar<bq,\qquad
         q>\left(\frac{x^2}{\lambda_h^2 b}\right)^{1/3}.
\]
The center congruences hold for the product ratio of any two such blocks. The even-length height bound uses one-way LCM divisibility. For odd lengths the denominators of reduced center slopes must grow at least on the displayed scale.

For the even congruence use the paired factors $Z^2-j^2$ at $Z=X,Y$, for odd $1\le j\le k-1$. The common factor $2^{-k}$ disappears in the product ratio. For odd length use $Z\prod_{j=1}^h(Z^2-j^2)$ at $Z=x,y$ and remove the central ratio $r/q$. At a prime $p\mid g$ write $p^e\Vert g$, $p^f\Vert d$. If $e>f$, every normalized factor $1-Z^2/j^2$ is a unit congruent to 1 modulo $p^{2(e-f)}$ in the local ring of rationals with denominator prime to $p$. Hence the even product ratio $b/a$, or the odd paired product ratio $bq/(ar)$, has the same unit congruence. In the latter case cross-multiplication remains valid even if the displayed numerator and denominator have common factors. This proves the two divisibilities. For odd length the paired product ratio is strictly greater than 1 because $y>x>h$. For even length $g$ is odd and divides $2\Delta$, hence $d\mid\gcd(\lambda_k,\Delta)$. Under one-way divisibility $b\le Q\le\lambda_k/d$, so $g^2\le d^2(b-a)<d\lambda_k\le\lambda_k^2$. For odd length $g^2\le d^2(bq-ar)<\lambda_h^2bq$ and $x=gq$.

The companion integer checks cover arbitrary positive disjoint blocks for the two congruences, and arbitrary starts including overlaps for the defect budget. They illustrate the integer statements and supply no unrestricted exclusion.
