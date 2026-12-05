# Finite exceptions at each third input in an adjacent-ratio Pell family

Fix integers $p\ge2$, $s\ge1$. Write $t=2p+1$, $A=(p+1)^2(ts-2)$ and $B=2(p+2-s(p+1)^2)$. For every integer $r>s$ take

$$a=sp-1,\qquad b=rp-1,\qquad c=Ar+B-1.$$

Here $B<0$ and $A>p$. The identity $p^2(1+ct)=(p+1)^2(1+at)(1+bt)$ forces a square at $t$; $p$ divides $1+at$. At input one the square condition is $sr(Ar+B)=\square$. For fixed $p,s$ these are quadratic Pell conditions on $r$.

**Theorem.** For every fixed positive integer $x$ different from $1,t$, only finitely many integers $r>s$ have square values at all three inputs $1,t,x$. Therefore for any fixed cutoff $H$ all but finitely many members of any infinite Pell sequence in this family have no third mark through $H$.

**Proof.** Let $F_x(r)=(1+ax)(1+bx)(1+cx)$. Up to nonzero rational constants, the two roots of $F_1$ are $0,-B/A$. The two roots of $F_x$ are

$$u=(x-1)/(px),\qquad v=((1-B)x-1)/(Ax).$$

For $x>1$, $u>0$ and $v>-B/A>0$. The expression $A(x-1)-p((1-B)x-1)$ is $(s(p+1)^2-p-2)(x-t)$. Thus $u=v$ holds exactly at $x=t$. To check the remaining possible collision $u=-B/A$, put $d=s(p+1)^2-2=A+pB$. A collision would give $dx=A=td-2p^2$, hence $d$ divides $2p^2$. For $s=1$, $p^2<d<2p^2$, since $d-p^2=2p-1$ and $2p^2-d=(p-1)^2$. For $s\ge2$, $d\ge2p^2+4p>2p^2$. Neither interval permits divisibility.

The product $F_1(r)F_x(r)$ is a quartic with four distinct roots. Consequently the smooth projective model of $Y^2=F_1(r)F_x(r)$ has genus one (the four simple branch points of the double cover of the projective line). The affine curve is nonsingular. At every qualifying integral $r$, an integer $Y$ is obtained by multiplying the two integral ordinates. Siegel's integral-point theorem gives a finite set of such $(r,Y)$. Taking the finite union over $1\le x\le H$ other than $1,t$ gives the last claim. This application of Siegel is a mathematical proof and supplies no effective upper bound on the exceptional $r$.

Serge Lang gives the general integral-point theorem in [*Fundamentals of Diophantine Geometry*, Chapter 8](https://doi.org/10.1007/978-1-4757-1810-2_8).

**An explicit infinite sequence.** Set $p=9,s=26$, so $a=233,t=19,A=49200,B=-5178$. Put $D=4A\cdot26=5116800$. Starting from $(U,V)=(339671622,150162)$ (giving $r=3452$), multiply $U+V\sqrt D$ repeatedly by $(65599+29\sqrt D)^2$. The latter factor has norm one as $65599^2-D\,29^2=1$. Consequently $U^2-DV^2=B^2$ is preserved. Its real coefficient is $1+2D\,29^2\equiv1\pmod{2A}$ and the mixed term in the new $U$ is a multiple of $D$, so $r=(U-B)/(2A)$ stays integral. All terms are positive and grow strictly. Rearrangement gives $r(Ar+B)=26V^2$, which forces the mark at one. The first coefficient triple is $(233,31067,169833221)$. The finite-exception theorem thus applies to a concrete infinite set of distinct models.

**Finite construction.** For $7\le p\le120$, $1\le s\le32$, $s<r\le10^{16}$ the exact norm enumeration found 124 certified two-mark triples. A direct scan of all inputs $x\le5000$ added no further marks. For $(a,b,c)=(15,143,80088)$ the wider projection discovered the third input $5005$, with $y=4640947884$. This is an explicit example of a third input strictly beyond the initial cutoff. These results do not determine whether any model has six positive input values at unrestricted height.

After testing local square classes on all 364 triples with coefficients in $[1,14]$ against a direct scan of $x\le500$, the same projection was applied to all 124 constructed curves through $x\le10^{40}$. Exactly 123 have only the two forced inputs in this range. The remaining triple has precisely the three inputs $1,33,5005$ listed above. The small direct construction test also recovers this third input when run with $p\le16,s\le5,r\le350,x\le6000$.
