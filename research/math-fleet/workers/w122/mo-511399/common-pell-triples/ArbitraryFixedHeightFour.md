# Fixed heights on adjacent Diophantine extensions

Let $a<b$ be positive integers, $N^2=ab+1$, and let $P^2=1+au$, $Q^2=1+bu$. Put $w=Nu+PQ$ using signed roots and $v=( (NP+aQ)^2-1)/a$. Then $w^2=1+uv$. The last coefficient $C=u+v+2w=a+b+2(N+1)w$ works at both $u,v$. For every such positive triple its primitive regular mark is $2gw/(N-1)$ when this quantity is a positive integer, where $g=\gcd(a,b,C)$.

There are two rational fixed-height candidates $h_a=a/[2(N+1)]$, $h_b=b/[2(N+1)]$. For $F(x)=(1+ax)(1+bx)(1+Cx)$ direct multiplication gives
\[
 F(h_a)=(1+ah_a)((N+1)P+aQ)^2/4,\qquad
 F(h_b)=(1+bh_b)((N+1)Q+bP)^2/4 .
\]
If both $gh_a,gh_b$ are integers, let $g_0=\gcd(a,b)$ and $a=g_0A,b=g_0B$. Since $2(N+1)$ divides $a^2$ and $b^2$, it divides $g_0^2$. Put $k=g_0^2/[2(N+1)]$. Then $N-1=2kAB$ and $g_0^2=4k(1+kAB)$. The two factors on the right after removing 4 are coprime, so $k$ is a positive square. Hence $1+ah_a=1+kA^2$ lies strictly between consecutive squares, and likewise for $b$. All original factors are positive. This prevents simultaneous fixed marks in the primitive chart.

## An infinite family with four distinct positive inputs

Choose an odd integer $h\ge3$ and any integer $m\ge0$. Set
\[
 z=2h^2+1+4h^4m,\quad a=h+2hm(2h^2+1)+4h^5m^2,\quad
 b=4h(ah+1),\quad N=2ah+1.
\]
Then $1+ab=N^2$, $\gcd(a,b)=h$, $h_b=h$, and $1+bh=z^2$. Set $M$ equal to the matrix with rows $(N,a),(b,N)$ and write $(P_j,Q_j)=M^j(1,1)$. The integers $u_j=(P_j^2-1)/a$ satisfy $1+bu_j=Q_j^2$ at every signed index. Starting at zero, the matrix coefficient formula gives $u_{j+1}=(2N^2-1)u_j+(a+b)+2NP_jQ_j$, proving integrality. Put $w_j=Nu_j+P_jQ_j$.

Modulo $a$, one has $w_j\equiv4h j^2+(4h+2)j+1$. For instance the affine recurrence for $w_j$ has coefficient $4N^2-2$, constant $2N(a+b)$, and neighbors $w_{-1}=-1,w_0=1$. These assertions follow by squaring the matrix transformation or substituting $w_j=Nu_j+P_jQ_j$. Reducing modulo $a$ gives second difference $2(a+b)\equiv8h$ and the displayed quadratic for every signed index. At $j_0=(h-1)/2+h^3m$ this quadratic equals $ah^2$, by the formula for $a$.

At every $j\equiv j_0\pmod a$ one has $a\mid w_j$, so the three coefficients $a,b,C=a+b+2(N+1)w_j$ have gcd exactly $h$. Divide by $h$. The primitive triple has the four positive integer marks
\[
 h^2,\quad h u_j,\quad h u_{j+1},\quad w_j/a
\]
for every sufficiently large positive $j$ in the progression. Here is one way to check the distinctness assertion. Write $\lambda=N+\sqrt{N^2-1}>1$. The matrix formula gives $u_{j+1}/u_j\to\lambda^2$ and $w_j/u_j\to\lambda$. In this family $ah=(N-1)/2<\lambda$ while $ah\lambda>1$. Thus for all sufficiently large positive inputs $h^2<hu_j<w_j/a<hu_{j+1}$. The positive coefficients are eventually strictly ordered as well. This gives independently unbounded choices of $h,m,j$. The program additionally validates individual negative indices directly before reporting them.

For $h=3,m=0$, $j=-2$ yields $(1,40,43121)$ with marks $9,255,1077,368448$ and $j=1$ yields $(1,40,81601)$ with $9,483,2039,697224$. The first 67 checked instances in the compact index test include coefficients up to 14,934 decimal digits. These are four-input constructions.

## A single prescribed fixed mark of arbitrary size

An independent construction from the W100 peer review realizes every desired positive integer $m$ as a fixed primitive mark from the smaller coefficient. Write $B=m+1+m^2(m+1)^2$, $T=1+2m^2(m+1)$, choose $r=1+4m^2j$, $j\ge1$, and put $A=4mB$, $E=(r^2B-1)/m$. Then $\gcd(A,E)=1$: $E$ is coprime to $B$, odd, and congruent to one modulo every prime divisor of $m$. Set $a=rA,b=rE$, so $a<b$, $N=2r^2B-1$ and $ab+1=N^2$. Now $h_a=m/r$ and $1+ah_a=T^2$. For any integral adjacent pair as above $C=a+b+2(N+1)w$ has gcd exactly $r$ with the first two coefficients. The fixed input on the primitive triple is $m$. This last construction asserts one fixed mark and the adjacent marks; no generic regular fourth is claimed for all $m$.
