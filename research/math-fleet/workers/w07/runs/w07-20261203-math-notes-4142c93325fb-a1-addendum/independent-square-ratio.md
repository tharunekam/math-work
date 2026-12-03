# Independent audit of the Euler-defect square ratio

For any solution of $k\sigma(n)=(k+1)n+k-1$ with odd $k\ge3$, write $n=q^{4t+1}M$ with Euler prime $q$ and ordinary cofactor $M=s^2$. The residual claim is valid: at $t=2$, the number $g(q+1)/(k+1)$ cannot be a rational square, regardless of the number or sizes of the ordinary prime factors. Here $g=kq\sigma(M)-(k+1)(q-1)M$ is the Euler defect. The initial review request's shorthand $q-k$ was corrected during review. All assertions below use the displayed defect.

**Inputs.** Every prime divisor of $n$ exceeds $k$. Consequently $n$ is odd and $3\nmid n$. The Euler decomposition gives $q\nmid M$ and $q\equiv1\pmod4$. Also $q\equiv1\pmod3$: if $q\equiv-1\pmod3$, then $\sigma(q^{4t+1})\equiv0$ while $M=s^2\equiv1$ and $n\equiv-1$. The two sides of the original equation are then $0$ and $-2$ modulo 3. [Derivation of the prime and Euler conditions](https://github.com/tharunekam/math-work/blob/e48b65758faa2966e0f78ddb03ba90548917bb72/research/math-fleet/workers/w07/runs/w07-20261203-math-notes-4142c93325fb-a1/research-resume/mccranie-audit/reduction-audit.md)

**Identity and coprimality.** Multiplying the original equation by $q$ and using $(q-1)\sigma(q^e)=q^{e+1}-1$ gives

$$g\sigma(q^e)=(k+1)s^2+(k-1)q,\qquad e=4t+1.$$

Thus $g>0$. Both $kq$ and $\sigma(M)$ are odd, so $g$ is odd. Put $w=(k+1)/2$, $u=g(q+1)/2$ and $H=\sum_{j=0}^{2t}q^{2j}$. Factoring $\sigma(q^e)=(q+1)H$ gives

$$uH=ws^2+(w-1)q.$$

Here $u$ is odd because $q\equiv1\pmod4$. A prime dividing both $u$ and $w$ would divide $q$ by this identity, impossible since $0<w<q$. Since $g(q+1)/(k+1)=u/w$ is in lowest terms, if it is a rational square then $u=U^2,w=V^2$ for positive integers $U,V$, with $U$ odd.

**Congruences.** Both $s^2$ and $U^2$ are $1$ modulo 8, and $H\equiv2t+1\pmod8$. Therefore

$$ (1+q)V^2\equiv 2t+1+q\pmod8.$$

For odd $V$ this requires $t\equiv0\pmod4$. For even $V$, the left side is divisible by 8, so $2t+1\equiv-q\pmod8$. In particular, if $t\equiv2\pmod4$, the odd-$V$ condition fails, and in the even case $2t+1+q\equiv2\pmod4$. This covers $e=9$. Modulo 3, the same identity gives $(2t+1)U^2\equiv2V^2-1$. If $t\equiv1\pmod3$, this asks for $V^2\equiv2\pmod3$, which is impossible. This covers $e=5$.

These are necessary conditions on the square ratio. They exclude that ratio at $e=9$ and in the stated congruence classes of $t$. They do not exclude a McCranie solution with a nonsquare ratio, or prove nonsquareness for every other exponent.

**Author-note readback.** I checked [euler-square-coefficient.md](euler-square-coefficient.md), SHA-256 `1c60dd7baa3fc785d8bfa1f80655b75401e498c75fa5bb35e9eeb585137a5922`. Its exponent classes $e\equiv9\pmod{16}$ and $e\equiv5\pmod{12}$ are exactly those above. Its remaining mod-8 table and the refinements modulo 3 are correct: $t\equiv0\pmod3$ requires $3\nmid UV$, and $t\equiv2\pmod3$ requires $3\mid V$ and $3\nmid U$. I found no gap in that version.
