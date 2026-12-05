# Exact extrema for square exponents in both shift sets

Take $D=\{2\cdot4^{j^2}:j\ge0\}$ and $E=\{4^{j^2}:j\ge0\}$. In the notation of the uniform-profile proof, $a=b=1$. For $C_A(N)$ the number of ordered pairs with sum below $N$,
$$
\liminf_{N\to\infty}\frac{C_A(N)}{N\log_4N}=\frac{15}{4},\qquad
\limsup_{N\to\infty}\frac{C_A(N)}{N\log_4N}=\frac{76}{17}.
$$
The ratio is $304/255$. The extremal fractions of the cumulative representation mass on the actual disagreement rows are $7/15$ and $21/38$.

## Proof

Use $F,u,H$ from the uniform-profile proof. Write $t=1+s$ with $0\le s\le1$ and consider both phases $t$ and $2t$ to cover $[1,4]$. After subtracting the mixed term $2$, the profiles are
$$
 P(t)=\frac{1+2F(s)+F(t/2)}{t},\qquad
 Q(t)=\frac{1/2+F(s)+2F(t/2)}{t},
$$
since $u(2t)=4F(t/2)$. The first-digit recurrence gives $F(t/2)=3/4+F(2s)/4$ for $s\le1/3$, and $F(t/2)=1$ for $s\ge1/3$.

The digit coupling gives $F(x)\ge x$ on $[0,1]$. When $s\le1/3$, $tP(t)\ge7/4+(5/2)s$ and $tQ(t)\ge2+2s$. When $s\ge1/3$, $tP(t)\ge2+2s$ and $tQ(t)\ge5/2+s\ge(7/4)(1+s)$. Hence $P,Q\ge7/4$, with equality at $P(1)$ and $Q(2)$.

The envelope recurrence gives $H(21/17)=4/17$, attained at $s=5/12$. Thus
$$
 tP(t)\le2+2F(s)\le(42/17)(1+s),
$$
with equality at $t=17/12$ since $F(5/12)=3/4$ and $F(17/24)=1$. The same recurrence gives $H(2)=0$, so $F(x)\le2x$ for $x\ge0$. On $0\le s\le1/4$, $tQ(t)=2+F(s)+F(2s)/2\le2+4s$, whence $Q(t)\le12/5$. On $1/4\le s\le1$, $tQ(t)\le5/2+2s$, which gives $Q(t)\le12/5$ again. Since $12/5<42/17$, the maximum self profile is $42/17$. Adding the mixed term gives the stated extrema.

Let $B(n)=2\#\{(d,e)\in D\times E:d+e\le n\}$ and let $\mathcal D=\{n:r_A(n)\ne B(n)\}$. For $4^m\le N\le4^{m+1}$ the disagreement set lies in $X+X$ or $Y+Y$, whose combined support below $N$ has $O(m3^m)$ elements. The whole baseline on those rows is $O(m^2 3^m)=o(Nm)$. The total mixed baseline is $2Nm+o(Nm)$ uniformly in phase. Consequently the exceptional mass fraction is $1-2/(C_A(N)/(Nm))+o(1)$. Its extreme limits are $1-2/(15/4)=7/15$ and $1-2/(76/17)=21/38$.
