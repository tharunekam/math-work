# Exact cross distances under a relative rotation

For finite $A,B\subset\mathbb C$, attach the pair
$$
S(a,b)=(|a|^2+|b|^2,\ b\overline a)
$$
to each ordered edge in $A\times B$. Let $D$ be the set of distinct pairs and put $q=|D|$. The templates may be empty or contain the origin. At a unit phase $u$, the squared cross length of the edge with pair $(E,z)$ is $E-2\operatorname{Re}(uz)$. Equal signatures give the same length at every phase.

For two distinct signatures $(E,z),(F,w)$, write $v=z-w$ and $t=(E-F)/2$. If $v\ne0$, their lengths agree exactly at the unit solutions of $\operatorname{Re}(uv)=t$. Both candidates are explicit,
$$
u=\frac{t\pm i\sqrt{|v|^2-t^2}}{v}.
$$
Lean's real square root is total. If its argument is negative, the candidates have norm greater than one. If $v=0$, the energies differ and there is no unit solution. Lean's total division gives zero in this case.

The union of these candidates gives a finite set $U$ with $|U|\le 2q(q-1)$. At a unit phase the cardinality of the actual, unsquared Euclidean cross spectrum is at most $q$. It is strictly less than $q$ exactly when $u\in U$. Outside $U$ each realized cross distance has exactly the edges bearing its signature. The common translation of both point sets has no effect. The Euclidean transport is in PhysicalRotationSpectrum.lean.

The phases $(1+ik)/(1-ik)$ are unit and distinct for nonnegative integers $k$. Some $k\le |U|$ therefore attains the exact maximum. If arbitrary relative translation is also allowed, forbid the quotients $(a-c)/(b-d)$ for distinct ordered edges. A unit phase outside this second set makes all oriented displacements distinct. After the parabolic translation $(t,t^2)$ supplied by the separate translation theorem, every cross length is distinct, avoids every internal length, and is rare. For $N=|A||B|$, the two search bounds are
$$
k\le N(N-1),\qquad t\le N\bigl(2(N-1)+4(1+|A|^2+|B|^2)\bigr).
$$
Natural subtraction is used when $N=0$. The statements apply to the indicated generic phases or chosen rigid motions.

The two exact integer replays include templates through the origin, empty templates, repeated signatures, and exceptional phases. The first checks 69,632 placements. The second constructs a suitable rigid placement for each of 4,096 ordered template pairs.
