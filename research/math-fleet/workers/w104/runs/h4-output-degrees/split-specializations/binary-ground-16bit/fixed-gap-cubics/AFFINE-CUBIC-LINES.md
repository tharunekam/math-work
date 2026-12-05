# Every affine family of binary cubics has finitely many exceptional parameters

Let $A(t)=a_0t+u$, $B(t)=b_0t+v$ be fixed integer affine functions with positive slopes and integral intercepts. At parameters with both gaps positive put
$$d_t=1+2^{A(t)}+2^{A(t)+B(t)}.$$
For all but finitely many such integers $t$, the original derivative $(x+1)^{d_t}+x^{d_t}$ assumes one value on at least six distinct physical inputs in every binary field of sufficiently large degree $m$. For each good $t$, the explicit sufficient condition is
$$2^{m/2}\ge2(d_t-3)^2(d_t-5)+9.$$
There is a terminating procedure that determines every exceptional $t$ on the specified line. The procedure may be extremely expensive. The constant-slope-zero cases with one positive varying gap follow from the prior fixed-gap theorem. The conclusion allows exceptions on individual lines; it does not classify all binary cubics simultaneously.

The main inputs are the [classification of cubics with some gap at most nine](GAPS-SEVEN-TO-NINE.md), the [one-field criterion](../../ONE-FIELD-TEST.md), and the [smooth-neighbor Pell calculation](../FIXED-GAP-PELL.md). For any fixed positive gaps $A,B$ the splitting constant degree divides $2\operatorname{lcm}(A,B)$. At every point in a field of odd degree $p$, the original derivative has nonzero formal derivative: critical rational points would require a nontrivial common divisor of $2^p-1$ and $2^B+1$, since $d-1=2^A(2^B+1)$. These numbers are coprime. A simple six-input fibre over an odd prime degree $p\nmid AB$ therefore identifies a binary geometrically irreducible three-pair component. The theorem above refers to this stronger component property.

## All radial directions at every sufficiently large coprime prime

First let $A=at$, $B=bt$, and choose a prime $p\ge200$ not dividing $ab$. Let $r=b/a$ modulo $p$. There is a nonzero residue class of $t$ giving six original inputs over $\mathbb F_{2^p}$. If $r=-1$, take $at=1$ modulo $p$. The three exponent positions are $0,1,0$, and the resulting power is the Frobenius fourth power. Every input has the same derivative.

Otherwise place $0,r,\ldots,9r$ on a circle of circumference $p$. A gap of at most $p/10$ between neighbors gives $1\le j\le9$ and an integer $s\equiv rj\pmod p$ with $|s|\le p/10$. The positions $0,j,j+s$ are distinct. After translating by minus their minimum they give a fixed ordinary binary cubic of span $N\le p/10+9$. Since two positions are at distance $j$, at least one neighboring gap is at most nine. Translation of bit positions acts by an output Frobenius in the test field; it preserves the number of inputs in each fibre. If its normalized exponent is $13$, double all three positions instead. Their span is then six and the normalized exponent is $81$. For the other cubics the established Hasse threshold is less than $2^{3N+4}\le2^{p/2}$ for all $p\ge200$. Thus $t\equiv j/a$ (or $2j/a$ when doubled) is a good residue. Its two gap residues are nonzero, so the constant-degree criterion applies to every positive scale in the class.

## Prime specializations of an arbitrary affine line

Put $g=\gcd(a_0,b_0)$, $a=a_0/g$, $b=b_0/g$, and $x=gt$. All primes below may be taken coprime to $g$. Work with endpoints
$$I=A+B=(a+b)x+(u+v),\qquad J=A=ax+u,$$
so the three positions are $0,J,I$. Write $M=a+b$, $w=u+v$ and $C=Mu-aw$. Then $MJ=aI+C$.

Suppose $M\ge7$. There is a nonzero $j\in[-9,9]$ with
$$h=\gcd(aj+C,M)=\gcd(j-w,M)\le M/7.$$
For $7\le M\le19$, the eighteen signed choices cover every nonzero residue; one of $w+1,w-1$ is a nonzero residue and works. For $M\ge20$ the eighteen residues are distinct. At most $\sum_{k=1}^6\varphi(k)=12$ elements of $\mathbb Z/M\mathbb Z$ have additive order at most six. Apply this count to $j-w$.

The residue $-(aj+C)/h$ is a unit modulo $M/h$. Dirichlet's theorem gives arbitrarily large primes
$$p\equiv -(aj+C)/h\pmod {M/h},\qquad p\nmid gM.$$
Prescribe $I\equiv j\pmod p$ by selecting a residue of the original parameter $t$. The corresponding representative of $J$ is the integer
$$J_p=(aj+C+hp)/M.$$
For large $p$, it is positive and exceeds $|j|+3$. The positions $0,j,J_p$ are distinct, have a neighboring gap at most nine and span at most $p/7+O_{a,b,u,v}(1)$. Their normalized exponent is different from $13$ for large $p$. Its explicit Hasse threshold is below $2^{p/2}$ because $3/7<1/2$. Both original gaps $J_p$ and $j-J_p$ are nonzero modulo $p$. This therefore supplies a good parameter residue for infinitely many computable primes. Primes may simply be tested in the displayed progression until the exact inequalities hold.

If $M\le6$ then $c=\min(a,b)\le2$. Use the corresponding gap itself as the short coordinate, of the form $cx+e$. Choose a signed $j$ with $4\le |j|\le9$ and $j\equiv e\pmod c$. This gives at least six choices. Prescribe $x=(j-e)/c$ modulo arbitrarily large primes coprime to $g$. At that signed integer value the other gap and the total span are each nonconstant affine functions of $j$. Discard their at most two zero choices. The three resulting integer positions are distinct, have a neighboring gap at most $|j|\le9$, and have span at least four. Their normalized exponent is different from $13$. Their span is constant as $p$ grows, so the Hasse inequality eventually holds. The signed specialization gives a valid class for all large positive parameters in that congruence class: both actual gaps are positive and their residues are nonzero.

Dirichlet's theorem in the form used here is [Andrew Sutherland, MIT 18.785, Theorem 18.1](https://math.mit.edu/classes/18.785/2021fa/LectureNotes18.pdf).

## Two adjacent good scales and a finite exhaustive test

Choose distinct good primes $p,q$ and corresponding residues $t_p,t_q$ from the applicable construction. Choose $T$ by the Chinese remainder theorem with $T-1\equiv t_p\pmod p$ and $T+1\equiv t_q\pmod q$, sufficiently large that both gaps are positive for $T-1$ and $T+1$. The two fixed exponents $d_{T-1},d_{T+1}$ have binary three-pair components.

Form an explicit finite set $S$ containing two, all primes dividing $A(T-1)B(T-1)A(T+1)B(T+1)$, and every prime below the two explicit seed Hasse thresholds (in field-degree units). If $\ell\notin S$ divides $t-(T-1)$ or $t-(T+1)$, the exponent agrees with the corresponding seed as a power function over $\mathbb F_{2^\ell}$. Both target gaps remain nonzero modulo $\ell$. Hence this particular $t$ has a binary three-pair component.

Apart from $|t-T|\le1$, a remaining exception must have both neighbors of $|t-T|$ supported on $S$. The previous elementary Pell algorithm exhausts all these integers and terminates. For each surviving parameter test a sufficiently large odd prime degree coprime to both positive gaps. Every physical input in that degree is simple, and the explicit Hasse bound applies if a binary component exists. This decides each finite case exactly. The arguments check genuine physical inputs and commute with output Frobenius throughout.
