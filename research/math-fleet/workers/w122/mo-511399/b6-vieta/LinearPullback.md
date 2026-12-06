# All polynomial inputs on the linear four-input family

Set $b=48k^2+9k$ and $c=576b^3+432b^2+105b+8$. The complete list of $x\in\mathbb Q[k]$ making $(8x+1)(bx+1)(cx+1)$ square in $\mathbb Q[k]$ is
$$-1/8,\quad0,\quad3,\quad6,\quad24b+10,\quad72b^2+54b+13.$$
The substitution $k\mapsto-k$ includes the companion family $b=48k^2-9k$. For positive integral $k$ the four positive polynomial inputs are distinct. Additional inputs at isolated integer parameters are possible.

The Riemann–Hurwitz proof in FullCubic.md applies over the $k$-line. The roots of $b,c,b-8,c-8,c-b$ and infinity comprise at most $2+6+2+6+6+1=23$ places. The differences of squares in that proof have leading degree eight, the same excess as their common dominant square. Thus a nonconstant polynomial input has degree at most $4(23-2)=84$.

The two-factor product has square leading coefficient and its monic squarefree part $\delta$ has even degree. All its factors divide $(b-8)(c-8)$. Here $b=3k(16k+3)$ splits into distinct linear factors, and $b-8$ is an irreducible quadratic with discriminant $1617=49\cdot33$. The quartic $Q(b)$ with $Q(z)=z^2+3z/4+35/192$ is irreducible. Over $\mathbb Q(\sqrt{-6})$, solving $48k^2+9k=-3/8\pm\sqrt{-6}/12$ would require taking the square root of $9\pm16\sqrt{-6}$. The norm $1617$ is not a rational square, so these quadratics are irreducible over that field. Therefore the even-degree requirement selects both linear factors of $b$ or neither. The eight possible $\delta$ are the monic normalizations of $b^i(b-8)^j Q(b)^l$, where each exponent is 0 or 1.

Put $S=2bcx+b+c$ and write $(bx+1)(cx+1)=\delta Y^2$. The norm is $(c-b)^2$ with degree 12. For each $h=\deg x+8$, the coefficients of $S-Y\sqrt{4bc\delta}$ from $h$ through $13-h$ vanish at one infinity branch. All are linear in the unknown coefficients of $x,Y$.

There are four closed points above the zeros of $c-b$. Above $b=-1/4$ the residue field is $\mathbb Q(\sqrt{33})$. Above $b=-1/6$ there are the two rational points $k=-1/48,-1/6$. Above $b=-1/3$ the residue field is $\mathbb Q(\sqrt{17})$. These zeros are simple. At each closed point impose the same value and derivative conditions as in the full-cubic verifier, over its exact residue field. A rational number can be a square in $\mathbb Q(\sqrt d)$ only when it or its quotient by $d$ is a square in the rationals. Expanding each local equation into its rational and irrational components gives a rational linear system.

For $0\le\deg x\le84$, the eight twists give 27,880 systems. Full-column-rank augmented-rank certificates modulo 1009 eliminate 27,807. Exactly 73 systems remain, each with a unique rational solution, and every resulting norm is verified by multiplication. The final square test is on $(8x+1)\delta$. It leaves five nonzero sections. The original identity at $x=0$ supplies the sixth listed abscissa.

The executable takes a twist mask from 0 through 7 with bits corresponding to $b,b-8,Q(b)$. Its default degree range covers the entire proof. The receipt records the final sections and the system counts degree by degree.
