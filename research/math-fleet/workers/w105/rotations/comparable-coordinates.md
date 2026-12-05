# A stronger rotation obstruction with coordinates of comparable size

For every \(0<\varepsilon<1/4\) there are arbitrarily large represented integers \(n\equiv7\pmod8\) and primitive shell points \(X\) with initial error score one such that every rational orthogonal transformation producing two nonzero 5-smooth integral coordinates on \(X\) has common denominator greater than \(n^{1/4-\varepsilon}\). The initial score counts prime factors with multiplicity outside \(\{2,3\}\) and \(\{2,5\}\) for a best ordered pair of distinct nonzero coordinates. All other transformed coordinates may be rational for this obstruction.

**A supply of represented shell points.** Let \(R\) be large. For each prime \(R\le r\le2R\), choose coprime integers \(R\le u,v\le2R\) with \(u\equiv1,v\equiv7\pmod8\). There are \(\gg R^2\) such pairs. Indeed, Möbius inversion over odd common divisors \(j\le2R\) gives main term \((R^2/64)\prod_{p>2}(1-p^{-2})\) with total error \(O(R\log R)\), since each of the two individual progression counts is \(R/(8j)+O(1)\).

Define \(C=(r^2-1-u^2-v^2-2u-4v)/8\), an integer by the prescribed residues and oddness of \(r\). Choose \(0\le A<v\) such that \(uA\equiv C\pmod v\) and set \(B=(C-uA)/v\). The bounds on \(r,u,v\) give \(|A|,|B|\ll R\). Set \(z=1+4A,w=2+4B\). Then

\[
 2uz+2vw+u^2+v^2=r^2-1.
\]

Hence \(X=(1,r,z,w)\) and \(Y=(1,1,z+u,w+v)\) have the same squared norm \(n\asymp R^2\). Both are primitive and absolute values of \(Y\) yield a Sun representation. The congruences on \(z,w\) give \(n\equiv7\pmod8\).

For fixed \(r,z,w\), each pair \((u,v)\) that yields these coordinates defines a distinct ordered signed representation of the positive integer \(r^2+z^2+w^2-1\ll R^2\) as two squares. The two-square formula and the divisor bound therefore bound this multiplicity by \(O_\gamma(R^\gamma)\) for every \(\gamma>0\). For every fixed prime \(r\), the construction produces \(\gg_\gamma R^{2-\gamma}\) distinct pairs \((z,w)\), all in a box of sidelength \(O(R)\).

**Avoiding low-denominator row outputs.** Put \(D=\lfloor R^{1/2-\delta}\rfloor\), for fixed \(0<\delta<1/2\). The possible signed 5-smooth row outputs for a rational unit row on one of the constructed points form a set of size \(O((\log R)^3)\), by Cauchy–Schwarz. A row of denominator at most \(D\) is \((a,b,c,e)/d\) with \(d\le D\) and \(a^2+b^2+c^2+e^2=d^2\).

If \(c=e=0\), then for each \(d\) there are \(r_2(d^2)\ll_\eta D^\eta\) possibilities. For every row with \(b\ne0\), each output fixes at most one \(r\). Thus \(O_\eta(D^{1+\eta}(\log R)^3)\) primes suffice to discard all these possibilities. For sufficiently small \(\eta\) this is \(o(R/\log R)\), so many primes in the interval remain. Fix one of them. A row with \(c=e=b=0\) is necessarily \(\pm(1,0,0,0)\).

For the rows with \((c,e)\ne(0,0)\), write \((c,e)=k(c',e')\) with \(k>0\), primitive signed direction \((c',e')\), and \(h=\max(|c'|,|e'|)\). For that direction the number of rows is \(O_\eta(D^{2+\eta}/h)\). To see this, for each \(d\) choose \(k\le d/h\). The two remaining entries represent \(d^2-k^2(c'^2+e'^2)\) as two squares. A negative value gives no possibilities, zero gives one, and a positive value gives \(O_\eta(D^\eta)\) possibilities. For a fixed row and smooth output, the equation on \((z,w)\) is linear. Its integer solutions lie on one line with primitive direction \((e',-c')\), so at most \(O(1+R/h)\) of them lie in the box.

The total number of unit rows is \(O(D^3)\) by the Jacobi argument in `rotation-height.md`. Summing the additional \(R/h\) term separately, there are \(O(h)\) signed primitive directions with a specified maximum \(h\). Thus the number of excluded pairs for the chosen prime is at most

\[
 O_\eta\!\left((\log R)^3[D^3+R D^{2+\eta}\log(2D)]\right).
\]

Both powers of \(R\) in this bound are strictly below 2 when \(\eta>0\) is chosen sufficiently small in terms of \(\delta\). Now choose \(\gamma>0\) smaller than the saving in both powers. The excluded count is \(o(R^{2-\gamma})\), so a constructed pair remains. Only the first axis can yield a nonzero 5-smooth absolute coordinate. Two distinct rows of an orthogonal matrix cannot both lie on that axis. The identity then shows that the initial score is positive, and the positions \(1,r\) show it equals one.

Finally choose \(\delta<2\varepsilon\), so that \(D\ge n^{1/4-\varepsilon}\) for all sufficiently large \(R\). This argument gives a lower bound on the cost of rational rotations starting at the specified witnesses. It produces the successful representations directly and leaves the universal Sun conjecture open.

The finite check `verify_comparable.py` selects \((r,u,v)=(10007,10049,10103)\). Its source \((1,10007,35957,-40858)\) and witness \((1,1,46006,-30755)\) have squared norm 3062422063. The two independent row enumerators agree on every denominator through 30. Among 57,158 primitive nonaxis rows, 1,816 give nonzero integral outputs and none is 5-smooth.
