# An exact intersection distribution for independently generated Bose charts

Let $e$ be odd, $q=2^e$, $E=\mathbb F_{q^2}$, $F=\mathbb F_q$, and $V=q^2-1$. Fix a primitive element $\alpha$ of $E$. Let $D$ be the logarithms of the $q$ elements with relative trace $x+x^q=1$. Since $5$ is coprime to $V$, $5D$ is a Bose chart formed with another primitive generator. For $q\ge8$ it is outside the translation orbit of $D$. For a shift $t\in\mathbb Z/V$ let $C(t)=|D\cap(t+5D)|$. The complete distribution is

| Intersection size | Number of shifts |
|---:|---:|
| 0 | $(2q^2+q-10)/6$ |
| 1 | $q^2/2-q+2$ |
| 2 | $3q/2-2$ |
| 3 | $(q-2)^2/6$ |

In particular the charts share at most three labels after **any** translation. The result controls common labels. An integer union must also avoid repeated differences within and between its pieces.

## Reduction to a quintic

With $c=\alpha^t$, the count is the number of trace-one $x$ for which $cx^5$ also has trace one. All such $x$ are nonzero. On this line $x^q=x+1$, so the equation is
$$
(c+c^q)x^5+c^q x^4+c^q x+c^q=1.
$$
If $c\in F^*$ this becomes $x^4+x+1=1/c$. Writing $w=x^2+x\in F$ gives $x^4+x=w^2+w$, of absolute trace zero. On the affine line $x=x_0+s$, $s\in F$, the linear part $s^4+s$ has kernel $\{0,1\}$ because $\gcd(3,q-1)=1$. Its image therefore equals the absolute-trace-zero hyperplane. Since $e$ is odd, $1$ has absolute trace one. Precisely $q/2$ base-field scalars give two roots and all others give zero.

For $c\notin F$ put $a=c+c^q$, $b=c^q/a$ and $z=b^2+b$. Then $a\in F^*$, $b^q=b+1$ and $z\in F$ has absolute trace one. Conversely, each such $z$ has two possible $b$, and each pair $(a,b)$ gives exactly one $c=a(b+1)$. Set $y=x+b\in F$. The equation becomes
$$
y^5+(z^2+z)y+z+1/a=0.
$$
If $z=1$ there is one root for every $a$, since fifth powering permutes $F$. Otherwise $A=z^2+z$ is nonzero. Substituting $y=A^{1/4}v$, where fourth roots are unique in $F$, gives $v^5+v=B$. Here $B=0$ precisely when $a=1/z$, yielding exactly the two roots $v=0,1$.

For $B\ne0$ all roots are nonzero and their equation is $v^4=(v+B)/v$. On the projective line, every solution of this equation is fixed by a semilinear projectivity with field automorphism $\sigma:v\mapsto v^4$. Neither zero nor infinity solves the equation, since the Möbius map interchanges zero with infinity at zero and sends infinity to one. More explicitly consider $M^{-1}\circ\sigma$ with $M(v)=(v+B)/v$. If there are two distinct fixed points, use a projectivity over $F$ to move them to zero and infinity. In the new coordinate this map has the form $u\mapsto\lambda u^4$ with $\lambda\in F^*$. It has exactly one further fixed point because cubing permutes $F^*$. Hence the possible root counts for $B\ne0$ are zero, one and three. Equivalently, four distinct roots would have a cross ratio fixed by fourth powering outside $\{0,1\}$, which is impossible for odd $e$. We have now identified all shifts with two roots: $q/2$ in the base field, plus two for each of the $q/2-1$ eligible $z\ne1$.

## Exact counts

There are $q^2$ ordered ways to choose one point on each chart, so $\sum_t C(t)=q^2$. Every logarithmic nonzero difference not in the base-field subgroup occurs exactly once in each chart; every nonzero difference in the subgroup occurs zero times. Indeed, for $r\notin F$ the independent linear equations $\operatorname{Tr}(u)=\operatorname{Tr}(ru)=1$ have exactly one solution. For $r\in F^*$ this pair of equations forces $r=1$. Multiplication by five in the exponent group preserves the base-field subgroup. Thus $\sum_t C(t)(C(t)-1)=q(q-1)$, by matching the ordered nonzero differences from the two charts.

Writing $N_i=\#\{t:C(t)=i\}$, we now know $N_2=3q/2-2$, $2N_2+6N_3=q(q-1)$, $N_1+2N_2+3N_3=q^2$, and $\sum N_i=q^2-1$. Solving gives the table.

The independent enumerator constructs the full multiplicative group with an order-certified primitive binary polynomial, forms the relative trace-one set, and counts each translated intersection from its actual logarithm pairs. It checks all translations at $q=2,8,32,128,512,2048$. At $q=2048$ this includes 4,194,303 shifts. The result uses a fixed independent multiplier and gives a family where the previously studied common-generator label obstruction does not apply. It does not prove a lower bound at every square index or settle the Erdős 30 estimate.
