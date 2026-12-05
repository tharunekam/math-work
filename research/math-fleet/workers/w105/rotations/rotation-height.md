# A power lower bound on the height of a successful rational rotation

For each \(0<\varepsilon<1/8\), infinitely many integers \(n\equiv7\pmod8\) have an explicit Sun representation and a primitive integral point \(X\) on their four-square shell with the following property. Every rational orthogonal matrix carrying \(X\) to an integral vector with two distinct positive 5-smooth absolute coordinates has common denominator exceeding \(n^{1/8-\varepsilon}\). The common denominator is the least positive integer clearing the whole matrix. The point \(X\) has initial error score exactly one when the score counts prime factors outside the prescribed supports of the two chosen coordinates with multiplicity. The definition allows arbitrary coordinate order and signs.

Fix \(0<\delta<1/2\). Choose an odd prime \(r\in[R,2R]\) and a positive integer \(w\equiv2\pmod4\) in \([R^2,2R^2]\). Put

\[
 z=(r^2-5)/4,\quad X=(1,r,z,w),\quad Y=(1,1,z+2,w).
\]

The identity \((z+2)^2-z^2=r^2-1\) shows that these points have the same squared norm \(n\asymp R^4\). Both are primitive. Three odd coordinates and one twice an odd integer give \(n\equiv7\pmod8\). The point \(Y\) is admissible. Once \(R>5\), the first two coordinates of \(X\) contribute only one unwanted prime factor. The rest of the proof excludes score zero.

Let \(D=\lfloor R^{1/2-\delta}\rfloor\). Each rational unit row of denominator \(d\le D\) is an integer row \((a,b,c,e)/d\) with \(a^2+b^2+c^2+e^2=d^2\). Reducedness can be discarded in all upper bounds below. There are \(O(D^3)\) such rows in total. Indeed Jacobi’s four-square identity gives \(r_4(d^2)\le8d^2\sum_{h\mid d^2}1/h\). Write \(m(h)=\prod_{p^v\parallel h}p^{\lceil v/2\rceil}\). Then \(h\mid d^2\) if and only if \(m(h)\mid d\), and \(m(h)\ge\sqrt h\). Hence

\[
 \sum_{d\le D}r_4(d^2)\le 8D^3\sum_{h\ge1}h^{-3/2}.
\]

Rows with \(e=0\) number \(O_\eta(D^{2+\eta})\) for every \(\eta>0\). For each \(d\) choose \(|a|\le d\). There are \(r_2(d^2-a^2)\le4\tau(d^2-a^2)\ll_\eta d^\eta\) choices of \((b,c)\) when \(|a|<d\), by the two-square divisor formula and the elementary divisor bound. The endpoints \(|a|=d\) contribute two rows. Summing over \(a,d\) proves the estimate.

If an evaluated row gives a nonzero 5-smooth integer, its absolute value is at most \(\|X\|\ll R^2\) by Cauchy–Schwarz. There are \(O((\log R)^3)\) possible signed outputs since each is \(\pm2^i3^j5^k\) with all three exponents \(O(\log R)\).

For \(e=0\), discard the two axis rows \(\pm(1,0,0,0)\). Each other row has \((b,c)\ne(0,0)\), so \((a+br+c(r^2-5)/4)/d\) is a nonconstant polynomial of degree at most two. For each signed 5-smooth output there are at most two values of \(r\). Across all these rows we therefore discard at most \(O_\eta(D^{2+\eta}(\log R)^3)\) values of \(r\). Take \(\eta>0\) small enough that \((1/2-\delta)(2+\eta)<1\). The discarded count is \(o(R/\log R)\), while the prime number theorem gives \(\gg R/\log R\) primes in the interval.

Fix any remaining prime. For \(e\ne0\) and each signed 5-smooth output, the equation \((a+br+cz+ew)/d=u\) determines at most one \(w\). All such rows together discard \(O(D^3(\log R)^3)=o(R^2)\) values of \(w\). The required congruence class supplies \(\asymp R^2\) values. Pick any survivor. Only the two axis rows could then give a nonzero 5-smooth integer. Orthogonality allows at most one of those rows in a matrix. In particular, the identity cannot give two admissible coordinates, proving the score assertion.

Finally, choose \(\delta<4\varepsilon\). Since \(n\asymp R^4\), for large \(R\) we have \(D\ge n^{1/8-\varepsilon}\). Taking an unbounded sequence of \(R\) proves the theorem. A path of \(k\) rational orthogonal moves of denominator at most a fixed \(H>1\) has product denominator at most \(H^k\). On these inputs reaching an admissible integral point therefore requires more than \((1/8-\varepsilon)\log(n)/\log H\) moves, even if rational intermediate points are allowed.

All exclusions above are finite row tests for each fixed \(R,D\), so survivors can be found by direct enumeration. This lower bound concerns the cost of rotating these specified initial representations. Their exhibited admissible representations are immediate from the formula for \(Y\).

For a concrete instance, `verify.py` also tests \(r=10007,w=100140050\). The input \((1,10007,25035011,100140050)\) and its companion \((1,1,25035013,100140050)\) have squared norm 10654781489912671. Among all rational unit rows of reduced denominator at most 30, only the first coordinate axis can yield a nonzero 5-smooth integer on this input.
