# A split cubic giving four positive inputs

Let $v\ge2$ and $b>1$ be integers, let $c=1+vb$, and put $t=v-1$. Consider

$$
 p(S)=vS^3+(v-2)S^2+(1-b)S+b+1 .
$$

Every rational root $z$ gives a rational square at $x=vz^2-2z+1$. Consequently, whenever $p$ has three distinct rational roots and all three resulting abscissas are integers, the triple $(1,b,c)$ has at least four positive inputs. The fourth is $t$.

To see this, the root equation gives $b=vz^2(z+1)/(z-1)-2z-1$. Neither $z=0$ nor $z=1$ is a root. With $K=(z+1)/(z-1)$ and $x=vz^2-2z+1$, one obtains $b=1+K(x+1)$ and

$$
 (1+x)(1+bx)(1+cx)=
 \left((1+x)(1+Kx)(1+x/z)\right)^2.
$$

A rational square root of a nonnegative integer is integral. Moreover $x=v(z-1/v)^2+1-1/v>0$. Two distinct roots can give the same $x$ only if their sum equals $2/v$, which would force the third root to be $-1$ and $b=1$. The equality $x=t$ would force $z=2/v-1$, since $z=1$ is impossible. For $v=2$ this is zero. For $v>2$ it lies strictly between $-1$ and zero. The other two roots would then be opposites, making their product negative, whereas the product of all three roots is $-(b+1)/v<0$. This is impossible for three rational roots.

## A conic for every positive integer slope parameter

For any integer $s\ge2$ and integer $w$, write

$$
 v=(s-1)w,\quad t=v-1,\quad b=s^2(s+1)w-2s-1,\quad c=1+vb.
$$

The cubic already has the root $s$ and its mark is $s^2v-2s+1$. Put $P=(s-1)(s+3)$, $D=(s^2-1)(s^2+4s-1)$ and $B=s^2+2s-1$. If

$$
 y^2=Dw^2-4Pw+4,
$$

the remaining abscissas are

$$
 x_\pm=\frac{(s+1)Bw-2s-4\ \pm\ (s+1)y}{2}.
$$

Their sum and product are $U=(s+1)Bw-2s-4$ and
$V=s^2(s+1)^2w^2-(s+1)(s^2+4s+1)w+2s+3$.
The discriminant $U^2-4V$ is $(s+1)^2y^2$. The symbolic factorization in split_identities.py verifies that both roots give squares.

For every fixed $s\ge2$ this conic gives infinitely many different triples with four positive integer inputs. Indeed, $D=P^2+8(s-1)$ and $0<8(s-1)<2P+1$, so $D$ is positive and nonsquare. With $X=Dw-2P$, the equation becomes $X^2-Dy^2=-32(s-1)$ with initial solution $X=-2P,y=2$. A positive norm-one Pell unit has a positive power congruent to 1 in the finite ring $(\mathbb Z/2D\mathbb Z)[\sqrt D]$. Its successive powers times $-2P+2\sqrt D>0$ give $X,y\to+\infty$, retain $X\equiv-2P\pmod {2D}$ and $y\equiv2\pmod {2D}$, and hence give even positive $w$ and $y$ eventually. Since $B^2-D=4s^2$, both roots are eventually positive. Their slopes in $w$ are irrational, whereas those of $t$ and the marked root $s^2v-2s+1$ are rational, so all four marks are eventually different.

For $s=2$ this base change gives Christopher Sadowski's conic and its two conjugates. His independent fifth mark is the known polynomial of degree five. For $s=3$, after replacing $w$ by $(t+1)/2$, this gives the family proved in FourInputs.md.

There is also a section $w=s+3$, $y=P(s+3)+2$ for every $s$. With $k=s+1$ the coefficient triple then equals $(1,k^4-3k^2+1,k^6-7k^4+13k^2-3)$. The given four inputs are precisely $k^2-5$, $k^2-1$, and $k^4\pm 2k^3-3k^2\mp6k-1$. Alen Andrašek's polynomial family and Christopher Sadowski's five-input family are both reported by Andrej Dujella. [MathOverflow 511399](https://mathoverflow.net/questions/511399)

## Exhaustive enumeration without a denominator bound

For each rational root $z_i$, the integer $vz_i$ is a root of the monic integer cubic obtained by substituting $S=Z/v$ and multiplying by $v^2$. Set $d_i=v(z_i-1)$. Vieta gives

$$
 d_1+d_2+d_3=2-4v,\qquad d_1d_2d_3=-2v^3.
$$

Conversely, these equations determine a split cubic with

$$
 b=5v-3-\frac{d_1d_2+d_2d_3+d_3d_1}{v},\qquad
 x_i=v-1+2d_i+\frac{d_i(d_i-2)}{v}.
$$

The search keeps integer $b>1$ and integral $x_i$. The least absolute $d_i$ divides $2v^3$ and satisfies $|d_i|^3\le2v^3$. Its choice determines the sum and product of the other two, so one integer discriminant-square check suffices per divisor and sign. This exhausts all rationally split models in the stated $v$ range with these four integer inputs, without any bound on an individual root denominator.

The normalization with a first coefficient of 1 captures every primitive integral model of this construction whose three root abscissas are integral. To see this, write the original coefficients as $(a,b,c)$ with $c=a+b+abt$, and put $B=b/a$, $T=at$, $X=ax$. Eliminating $z$ from the two root identities gives the monic abscissa cubic

$$
 X^3-(2B+T)X^2+(B^2-2BT-4B-4)X-B^2T-4.
$$

The sum of the three normalized marks is $2b/a+at$. If they are all multiples of $a$, then $a^2\mid 2b$. Primitivity gives $\gcd(a,b)=1$, hence $a=1$.

The complete range $2\le v\le10^7$ produced 3,326 primitive models. The computation tested 56,673,648 signed divisor candidates after the necessary congruence filter. A separate implementation checked full signed divisor pairs through $v=400$. Substituting the resulting rational roots into their cubics and checking all 13,304 product-square witnesses directly passed on every model.

In an exclusive count that labels Andrašek's specialization first, 3,160 were in that polynomial family, three more in Sadowski's $s=2$ conic, one further in the $s=3$ conic, and 162 outside those labels. The two named positive-parameter conics overlap the polynomial family. An exact input scan through $2^{20}$ on every model found no fifth in that input window. A separate group calculation tested 838,152 signed combinations and two-torsion translates on the 3,326 curves. It recovered the four known larger Sadowski fifth inputs, including $4870844$ at $(1,55,276)$. These bounds leave open the possibility of another input elsewhere.
