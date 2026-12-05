# Fixed marks on rational lines of a split root configuration

Let the oriented middle-root ratio of a split cubic be $B/C$ in lowest terms, with $0<B<C$, and put $D=C-B$. Write $b/a=q/p$ in lowest terms for ordered positive integral coefficients $a<b<c$. If $L=Cp-Dq$ then $L>0$, and there is exactly one primitive triple for each such ordered pair:
$$
 (a,b,c)=(pL,qL,Bpq)/d,\qquad
 d=\gcd(L,Bpq)=\gcd(B,q-p)\gcd(D,p)\gcd(C,q).
$$
Indeed the shape equation $Cc(b-a)=Bb(c-a)$ fixes the rational ratio of all three coefficients and the displayed gcd makes them primitive. The primes shared with $B$, $p$ and $q$ are disjoint after intersection with $L$, since $(p,q)=(B,D)=(B,C)=(C,D)=1$. Reducing $L$ modulo these three integers gives the product. In particular $d\mid BCD$, uniformly in $p,q$.

**Theorem.** Fix this shape and a rational affine line in the $(p,q)$ plane. For two distinct specified positive integers $x_1,x_2$, only finitely many primitive triples on the line have both inputs marked. On a line $u q-v p=k\ne0$ in the interior $1\le v/u<C/D$, even one fixed positive mark occurs only finitely often, except possibly in the direction $v/u=B/D$. Here $u,v$ are positive coprime integers. At each fixed $d$, the only possible infinite fixed input in that direction is $4dD/k^2$. The statements have no coefficient-height bound.

**Proof.** A line containing infinitely many positive admissible pairs has a positive direction of the indicated form or the boundary $v/u=C/D$. A line through the origin has at most one reduced positive pair. On a remaining line write $p=p_0+ut$, $q=q_0+vt$, with $t$ integral. Pass to one of the finitely many $d$. Marking $x$ asks for the product of
$$
 d+xpL,\qquad d+xqL,\qquad d+xBpq
$$
times $d$ to be an integral square. No two share a complex root. Subtracting numerators forces $L=0$, $p=0$, $q=0$, or $p=q$, since the respective differences are $(q-p)L$, $Cp(q-p)$ and $Dq(q-p)$. In the first three cases one shared factor would equal $d$. In the last, the common value is $d+xBp^2>0$ since the line point is rational and real. If the line is parallel to $p=q$, that intersection does not occur.

Put $l=Cu-Dv$. When $l>0$ the factors are quadratic in $t$. For affine factors $s t+h$ and $w t+j$, the discriminant of $d+x(s t+h)(w t+j)$ is $x^2(sj-wh)^2-4dxsw$. Thus the possible repeated-root heights for the three quadratics are respectively
$$
 X_a=\frac{4d u l}{D^2 k^2},\qquad
 X_b=\frac{4d v l}{C^2 k^2},\qquad
 X_c=\frac{4d u v}{B k^2}.
$$
Equality $X_a=X_b$ would require $v/u=(C/D)^2>C/D$. Equality $X_b=X_c$ would require $Bl=C^2u$, while $l\le Bu$ and $B<C$. Equality $X_a=X_c$ is equivalent to $Bu=Dv$, giving $u=D,v=B$. Substitution then gives $X_a=X_c=4dD/k^2$. Away from the coincidence, deletion of square factors leaves at least four distinct roots, and a squarefree quartic or sextic gives genus one or two. Siegel's integral-point theorem gives finiteness. More explicitly, removing the repeated rational polynomial leaves ordinates with bounded denominator: the residual squarefree polynomial has fixed rational coefficients and is evaluated at integral $t$. Clearing a fixed denominator gives an integral-point problem. The finitely many zero denominators can be handled separately.

On the boundary $l=0$, $L$ is a positive constant. The first two factors are distinct linear polynomials and the third is quadratic. The product is a nonsingular quartic except possibly at the one height $X_c$. Thus on every allowed line, for each fixed $d$, at most one height escapes the finiteness argument. At least one of any two distinct specified heights is covered. A finite union over $d$ concludes the proof. The same argument applies to every fixed-width rational strip, a finite union of such lines. [Serge Lang, “Siegel's Theorem and Integral Points.”](https://doi.org/10.1007/978-1-4757-1810-2_8)

## Infinite examples and positive construction

On the exceptional line put $k=Dq-Bp$. Then $L=Dp-k$. At $x=4dD/k^2$, the first and last factors are the rational squares $((2Dp-k)/k)^2$ and $((2Dq-k)/k)^2$. The middle factor is a square exactly when $k^2+4(Bp+k)(Dp-k)=W^2$. The identity
$$
 U=2BDp+(D-B)k,\qquad U^2-BD W^2=(B^2+BD+D^2)k^2
$$
gives a direct Pell construction. If $BD$ is a square then the two integer factors of the fixed nonzero norm have only finitely many possibilities.

For every nonsquare integer $B\ge2$ take $D=k=1$. The norm equation has seed $U=B+1,W=1$, corresponding to $p=1$ and $q=B+1$. Take a positive norm-one unit in $\mathbf Z[\sqrt B]$ and raise it to a power congruent to $1$ in the finite ring modulo $2B^2(B+1)$. The ring element is a unit, so such a power exists. Multiplying the seed by all positive powers gives increasing positive integral $p=(U+B-1)/(2B)$ with $p\equiv1\pmod{B(B+1)}$. Then $q=Bp+1$, $d=B(B+1)$, and $x=4B(B+1)$ is permanently marked on infinitely many distinct positive primitive triples. This establishes that the one-mark exception occurs on infinitely many shapes.

For $B=2$, take $U+W\sqrt2=(3+\sqrt2)(17+12\sqrt2)^n$ for $n\ge1$. Since $U' = 17U+24W$ preserves $U\equiv3\pmod{24}$, $p=(U+1)/4\equiv1\pmod6$. The triple is $(p(p-1),(2p+1)(p-1),2p(2p+1))/6$. At $x=24$ its positive ordinate is $(2p-1)W(4p+1)$. The first member is $(57,117,247)$ with ordinate $150997$.

Ten algebraic identities in `ShapeRays.lean`, including the discriminant, norm, and concrete ordinate, compile with the pinned Lean 4.33.1 kernel. The use of Siegel's theorem and the genus argument are mathematical proofs in this document.
