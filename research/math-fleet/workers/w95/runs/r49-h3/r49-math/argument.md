# The exceptional prime 167772161

Write (z=167772161) and let (a) be the exponent of 2 in a hypothetical unitary perfect number. Hargrave's notation gives (K=z^e), (e\ge2), a set (S) of simple primes, and a disjoint union (S=T\cup U). The squarefree set (T) is closed. Write

\[
\rho(A)=\prod_{r\in A}(1+1/r),\qquad
Q_0=\{q\in S:z\mid q+1\}.
\]

The product equation and the proved chain estimate are

\[
2=(1+2^{-a})(1+z^{-e})\rho(T)\rho(U),\quad
\rho(U)\le\prod_{q\in Q_0}(1+2/(q-1)).
\]

The initial bound in `ThmC.kernelRho_le_of`, with `ThmC.two_sub_rhoT_le`, gives (2-1/1000<\rho(T)<2) on substituting (z=167772161). The ordinary squarefree gap certificates for an absent prime then force (B=\{3,5,7,19,31,223\}\subseteq T\). The instances for 3 and 5 are Hargrave's G1 and G2. The other four ordinary checker terms are supplied alongside this argument. Each certifies that if its corresponding prime is missing, a closed set has weight at most (2-1/1000) or greater than 2.

Since (\rho(S)\le 2), expanding the product outside the stem gives

\[
\sum_{r\in S\setminus B}\frac1r\le \rho(S\setminus B)-1
\le \frac{2}{\rho(B)}-1
=\frac{275}{131072}.
\]

For (q\in Q_0), let (w(q)=2z/(q-1)). Consider its odd prime children dividing (q+1), aside from (z). Every such prime is simple, occurs with exponent one in (q+1), and cannot divide a second (q'+1).

1. If (q) has a child (r\notin B), choose one. This gives an injection into (S\setminus B), and (2zr\mid q+1) gives (w(q)\le 1.01/r). The total is at most (1.01(275/131072)).
2. Otherwise (q+1=2^b z^jD) with (b,j\ge1) and (D\mid 19\cdot31\cdot223). Indeed (3,5,7) already divide (5+1,19+1,223+1), respectively, and these stem parents are smaller than (z). Thus they cannot also divide (q+1). If (D>1), the 49 explicit proper-divisor witnesses in `check_arithmetic.py` exclude (j=1) and (1\le b<8). Consequently (2^bz^j\ge256z), also when (j\ge2). Each (D>1) occurs at most once, as it contains a simple prime admitting only one parent. Since (q+1\ge2z), one has (2/(q-1)\le 2.01/(q+1)). The total charge in this case is at most ((2.01/256)\sum_{D\mid 19\cdot31\cdot223,\,D>1}1/D).
3. For (D=1) and (j=1), another 13 divisor witnesses force (b\ge14). For (j\ge2), sum over all (b\ge1). The charge is at most (2.01(2^{-13}+1/(z-1))) by two geometric sums. The pair ((b,j)) determines (q).

The three charges sum to (6792803018987/2203636989952000<1/300). Set (s=1/(300z)). For nonnegative (t_i) with sum at most (s<1), one has ((1-s)\prod(1+t_i)\le1). This follows by induction from ((1+t)(1-r-t)\le1-r). Thus (\rho(U)\le 1/(1-s)). Here (a\ge2^{23}\ge64), and so

\[
\rho(T)\ge\frac{2(1-s)}{(1+2^{-64})(1+z^{-2})}
>2-1/17645000000.
\]

Hargrave's proved squarefree gap theorem `ThmA.theoremA` gives the contrary strict bound for every closed (T) of weight below 2. This proves the claimed exceptional case. The exact final comparison and every integer divisor are replayed in `check_arithmetic.py`.

The newly generated Lean terms certify the four finite stem computations. The charge partition, injections, geometric-sum bounds and their composition with Hargrave's existing declarations still require a Lean formalization for a proof submission.
