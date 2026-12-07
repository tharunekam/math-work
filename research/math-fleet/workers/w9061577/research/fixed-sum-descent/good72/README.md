# The pair sum 72 cannot occur

Let the odd coordinates be $2a+1$, $2b+1$ and $z=2c+1$, and put $j=a+b+1$ and $d=a-b$. A solution of $P(a)+P(b)+P(c)=8782$, where $P(t)=t(t+1)(2t+1)/6$, gives $6j d^2=210768-2j^3+2j-z^3+z$. For $j=72$ the corresponding integral point on the scaled curve

$$E:\quad y^2=x^3-9x-14460768$$

has $x=-3z$ and $y=108d$. In particular $v_3(x)\ge1$ and $v_3(y)\ge3$. We show that no integral point on $E$ satisfies these two conditions. The rational point $P_0=(2242389,3357889740)$ comes from the surviving quartic representation $F(-5,1)=9$. Its corresponding $d=93274715/3$ is nonintegral.

## The Mordell–Weil group

PARI's exact two-descent gives rank interval $[1,1]$ for $E$ with $P_0$ supplied. The good reductions at 7 and 19 have respectively 8 and 15 points, which force trivial rational torsion, since each reduction is injective on torsion of order prime to its residue characteristic. The only affine double $x$ coordinate over $\mathbb F_7$ is 4, while $x(P_0)=2\pmod7$. Thus $P_0$ has no rational half.

We also rule out any higher index, using the quadraticity of the Néron–Tate height. Write a nonzero rational point as $(A/b^2,C/b^3)$, with integral $A,C$, positive $b$, and $\gcd(A,b)=\gcd(C,b)=1$. Every real point has $x>240$. Indeed $x^3-9x\le0$ for $x\le-3$, the same expression is at most 27 on $[-3,0]$, and it is at most $240^3<14460768$ on $[0,240]$. The naive logarithmic $x$ height is therefore $h_x=\log A$. The duplication numerator and denominator are

$$F=A^4+18A^2b^4+115686144 A b^6+81b^8=(3A^2-9b^4)^2-8AC^2,\qquad G=4b^2C^2.$$

Here $A^4\le F<10A^4$, using $x>240$. If $p\mid b$ then $p\nmid F$. For $p=2$ and odd $b$, an even $A$ gives odd $F$, and an odd $A$ gives $3A^2-9b^4\equiv2\pmod8$ and $v_2(F)=2$. For $p=3$ and $3\nmid b$, $3A^2-9b^4$ has valuation 1 or 2. If $v_3(C)\ge3$, the displayed square expression yields $v_3(F)\le4$, and otherwise $v_3(G)\le4$. Any common divisor $p\ge5$ gives $y\equiv f'(x)\equiv0\pmod p$ with $f(X)=X^3-9X-14460768$. Translate $f$ by $x$ over $\mathbb Z_p$. The polynomial $f(X+x)$ has linear coefficient divisible by $p$ and constant coefficient $y^2$ divisible by $p^2$, so the cubic discriminant is divisible by $p^2$. This is impossible because the absolute Weierstrass discriminant is $2^6 3^6\cdot11\cdot37\cdot40487\cdot117503$ and all the displayed factors are prime. It follows that $\gcd(F,G)\le324$.

Thus $4h_x(Q)-\log324\le h_x(2Q)\le4h_x(Q)+\log10$. Write $H(Q)=\lim_n 4^{-n}h_x(2^nQ)$, a quadratic height. Telescoping gives $h_x(Q)-(\log324)/3\le H(Q)\le h_x(Q)+(\log10)/3$. If $P_0=mQ$ for $|m|\ge3$, the uniform lower bound from $A>240$ and $H(P_0)=m^2H(Q)$ contradict $240^{27}>324^9\cdot2242389^3\cdot10$. Together with nondivisibility at 2 this proves $E(\mathbb Q)=\mathbb Z P_0$.

## The integral-point obstruction

The exact multiplication table gives $v_3(x(54P_0))=-6$ and $v_3(y(54P_0))=-9$. Its formal parameter $-x/y$ has valuation 3, so every multiple of $54P_0$ is in the depth-three formal subgroup. All 36 residues $k\in[1,53]$ with $3\nmid k$ represent 3-integral points. Each of the 18 even $k$ has $v_3(x(kP_0))=0$; each of the 18 odd $k$ has $v_3(y(kP_0))=2$.

For completeness, adding any depth-three formal point preserves both coordinates of an integral point modulo 27, even when the integral point has singular reduction. For a nonidentity formal point $(u,v)$ set $s=1/u$, $t=v/u^2$; their valuations are $2e,e$ with $e\ge3$. On $y^2=x^3+ax+b$, $t^2=s+a s^3+b s^4$. Adding it to integral $(x,y)$ gives
$$x'={x+(x^2+a)s-2yt+(ax+2b)s^2\over(1-xs)^2}=x-2yt+O(3^{2e}).$$
The chord slope $m=(t/s-ys)/(1-xs)$ has valuation $-e$ and $mt=1+O(3^{2e})$. Therefore $y'=m(x-x')-y=y+O(3^e)$. The identity point acts trivially. This proves from the table that every prospective integral source point must be $kP_0$ with $3\mid k$.

Finally $q=15973289$ is a good prime. The reduction of $P_0$ has exact order 3: its $y$ is nonzero and $(3x^2-9)^2=12xy^2\pmod q$, giving $x(2P_0)=x(P_0)$ and hence $2P_0=-P_0$. Thus all remaining multiples specialize to the point at infinity at $q$, whereas an integral affine point specializes to an affine point. This excludes the entire signed fiber $j=72$ at every height.

## Replay

Run `node good72.mjs` and `gp -fq rank.gp` in this directory. The JavaScript program uses integer arithmetic throughout, checks primality by trial division, builds every required rational multiple in lowest terms, and enumerates both small finite curves. The only value taken from descent is the upper bound in the rank interval produced by PARI. The conclusion concerns one signed pair sum. Other pair sums remain in the root problem.

For the canonical-height limit and quadraticity see J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., VIII.9, and for formal subgroups see IV.3 and VII.2. [Text](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf). The rank-interval contract is in the [PARI manual, ellrank](https://pari.math.u-bordeaux.fr/dochtml/ref/Elliptic_curves.html#ellrank).
