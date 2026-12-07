# A prime-row reassignment for the two nonsquare classes modulo five

Let \(P=\{p\text{ prime}:p\bmod5\in\{2,3\}\}\), and let \(Y_P(x)\) be the longest interval covered by one residue class for each available \(p\in P,\ p\leq x\). Then
\[
 \liminf_{x\to\infty}\frac{Y_P(x)}x
 \ \geq\ \frac{30667}{72700}=0.421829436\ldots .
\]
This improves the \(2/5\) obtained by using only the original centered affine rows for this same fixed prime support. The asymptotic deduction uses Green and Tao's unconditional theorem on linear equations in primes. The computation of its constant is given below and independently reproducible in [verify_five_switch.py](verify_five_switch.py). Historical priority is unassessed. The relevant antecedents include Richards's affine-divisor construction and the later work on gaps in values of quadratic forms. [Green–Tao, Corollary 1.7](https://arxiv.org/pdf/math/0606088) · [Richards](https://doi.org/10.1016/0001-8708(82)90051-2) · [Dietmann et al.](https://doi.org/10.1093/imrn/rnac130)

## Which sites need a new row?

Fix \(0<\epsilon<1/10\). Put \(N=\lfloor((1+\epsilon)x-2)/5\rfloor\) and let \(n_j=5(j-N)+2\) for \(0\leq j\leq 2N\). Every \(|n_j|\) is positive, at most \((1+\epsilon)x\), and is a nonsquare modulo five. Hence it has a factor in \(P\). The original row for \(p\in P\) is the unique solution of \(5j+2\equiv5N\bmod p\).

When a prime \(s\in P\) exceeds \(x/10\) and divides \(n_j\), the positive cofactor \(|n_j|/s\) is less than 11. If it exceeds one, it has a factor in \(\{2,3,5,7\}\). The factor 5 is excluded by the affine class. Keeping the rows of \(2,3,7\) therefore protects every such composite site, irrespective of how many rows of larger primes move. For a prime \(s\leq x\), the site whose absolute value is exactly \(s\) is unique: take the sign \(+\) if \(s\equiv2\bmod5\) and the sign \(-\) if \(s\equiv3\bmod5\). For sufficiently large \(x\) both ends of the centered interval extend past all of these signed primes. Any original uncovered site must likewise have absolute value equal to a prime of \(P\) in \((x,(1+\epsilon)x]\), since any multiple other than the prime itself would exceed the height. There are at most
\((\epsilon/2+o(1))x/\log x\) such sites by the prime number theorem modulo five.

## Reassigning three prime rows

Use triples \(p,q,r\in P\) subject to
\[
 x/10<p<x/5,\qquad x/5<q,r<x,\qquad
 q\equiv2,\quad r\equiv3\pmod5,\qquad q+r=10p.
\]
The two sites with signed values \(+q,-r\) are at distance \((q+r)/5=2p\). Change the \(p\)-row to their common class modulo \(p\); it now covers both. Put the \(q\)-row through the old unique signed \(p\)-prime site. The \(r\)-row is free to hit any prescribed external hole. The cofactor argument protects every other site that used these three rows. Vertex-disjoint triples admit these replacements simultaneously.

Write \(E\) for the number of triples and \(d_v\) for the number using prime \(v\). Give the triples independent random priorities and retain a triple when it has the smallest priority among all triples sharing any vertex with it, including itself. The retained triples are disjoint. Cauchy–Schwarz gives a matching of at least
\[
 \sum_e\frac1{|\Gamma[e]|}
 \ \geq\ \frac{E^2}{\sum_e|\Gamma[e]|}
 \ \geq\ \frac{E^2}{\sum_v d_v^2}.
\]
The prime ranges separate the \(p\) role from the other roles. The different classes modulo five separate the \(q,r\) roles.

## Why all four prime counts are unconditional

For each permitted residue of every independent variable, substitute \(u=5a+c\), with \(c=2\) or \(3\). Count triples on their bounded convex region, and ordered pairs of triples sharing a fixed *role*, summing over the shared prime as another variable. Thus the second moment involves three systems in three variables, rather than a binary prime conjecture at a fixed value. Removing the affine constants and the invertible rational change of coordinates, their forms are
\[
\begin{array}{l|l|l}
\text{count}&\text{forms}&\text{rank}\\ \hline
E&(p,q,10p-q)&2\\
\sum_{v\text{ in }p\text{ role}}d_v^2&(p,q_1,10p-q_1,q_2,10p-q_2)&3\\
\sum_{v\text{ in }q\text{ role}}d_v^2&(q,p_1,10p_1-q,p_2,10p_2-q)&3\\
\sum_{v\text{ in }r\text{ role}}d_v^2&(r,p_1,10p_1-r,p_2,10p_2-r)&3 .
\end{array}
\]
In each row, every two distinct forms have linearly independent linear parts. The codimensions are respectively 1, 2, 2 and 2. Green–Tao's unconditional Corollary 1.7 applies to all four systems. More directly, each five-form system is \((u,v_1,w_1,v_2,w_2)\) with \(w_i=A u+Bv_i\) and \(AB\ne0\). For \(u\) use the two parts \(\{v_1,v_2\}\), \(\{w_1,w_2\}\); neither spans \(u\). For \(v_1\) use \(\{u,v_2,w_2\}\), \(\{w_1\}\); for \(w_1\) use the same first part and \(\{v_1\}\). The other arm is identical. Thus the stronger complexity-one condition holds. Prime powers with exponent at least two contribute \(O(x^{d-1/2}\log^{O(1)} x)=o(x^d)\) to the von Mangoldt sum in \(d\) variables, since fixing one of the finitely many nonconstant forms leaves \(O(x^{d-1})\) lattice points. On these regions all five or three outputs are between \(x/10\) and \(x\), so each prime weight is uniformly \((1+o(1))\log x\). Diagonal pairs of identical edges are allowed in \(d_v^2\). Their weighted count is \(O(x^2\log^5x)=o(x^3)\), and dropping the boundary of the convex regions has no effect on the constants. [Green–Tao, *Linear equations in primes*, Corollary 1.7 and Conjecture 1.2](https://arxiv.org/pdf/math/0606088)

## Finite-place factors

For a \(k\)-form system in \(d\) variables and prime \(\ell\), the local factor is the fraction of tuples with all forms nonzero modulo \(\ell\), divided by \((1-1/\ell)^k\).

* If \(\ell\nmid10\), the progression substitution is bijective. In the edge system choose nonzero \(p\), then \(q\notin\{0,10p\}\), giving \((\ell-1)(\ell-2)\) tuples. In the shared-\(p\) system choose \(p\ne0\), then independently choose each \(q_i\notin\{0,10p\}\). For shared \(q\) choose \(q\ne0\), then \(p_i\notin\{0,10^{-1}q\}\). For shared \(r\) replace \(q\) by \(r\) in this argument. Each gives \((\ell-1)(\ell-2)^2\) tuples. This includes \(\ell=3\).
* At \(\ell=2\), the transformation \(5a+c\) is bijective. Each independent prime variable must be odd, and then every remaining form is odd. There is one allowed assignment among 4 or 8, with normalized factors 2 and 4.
* At \(\ell=5\), every parametrizing tuple is allowed. All output classes are fixed units, including \(10p-q\equiv-q\). The factors are \((5/4)^3\) and \((5/4)^5\).

Consequently with \(D=\prod_{\ell\nmid10}(1-1/(\ell-1)^2)>0\), the edge factor is \(C_3=2(5/4)^3D\); each of the three shared-role factors is \(C_5=4(5/4)^5D^2\). These formulas hold for every allowed choice of the independent residues modulo five, including different classes on the two \(p_i\). In particular \(C_3^2/C_5=5/4\).

## Real volumes and the constant

Set \(t=10p/x\). The range of \(q/x\) is an interval of length \(l(t)=t-2/5\) for \(1\leq t\leq6/5\), and \(l(t)=2-t\) for \(6/5\leq t\leq2\). The shared-\(p\) volume uses its square. For fixed \(u=q/x\in[1/5,1]\), the allowed interval in \(p/x\) has length \(g(u)=u/10\) up to \(4/5\), and \(g(u)=2/25\) thereafter. The formula for fixed \(r\) is the same. Thus
\[
 I=\frac1{10}\int_1^2 l(t)dt=\frac{23}{500},\quad
 J_p=\frac1{10}\int_1^2 l(t)^2dt=\frac{101}{3750},\quad
 J_q=J_r=\int_{1/5}^1 g(u)^2du=\frac{37}{12500}.
\]
The lattice covolumes are 25 for two variables and 125 for three. The \(p\) prime may be in either allowed class, giving two choices in the edge and shared-\(p\) systems, but four choices for \(p_1,p_2\) in the shared-\(q\) and shared-\(r\) systems. With \(L=\log x\),
\[
 E\sim \frac{2C_3I}{25}\frac{x^2}{L^3},\qquad
 \sum_v d_v^2\sim\frac{C_5(2J_p+8J_q)}{125}\frac{x^3}{L^5}.
\]
Therefore the matching has size at least \((M-o(1))x/L\), where
\[
 M=\frac{I^2}{4(J_p/2+2J_q)}=\frac{1587}{58160}.
\]
For each fixed \(\epsilon<2M<1/10\), its freed primes outnumber the external sites for all sufficiently large \(x\). The resulting covered length is \(2N+1=(2/5)(1+\epsilon)x+O(1)\). Take the liminf first and then the supremum over these fixed \(\epsilon\), obtaining \((2/5)(1+2M)=30667/72700\).

The exact rational and finite-field audit is supplemental to the general count above. The asymptotic prime-forms theorem is a published input. This improves the linear lower bound for one half-density prime family and gives no unrestricted growth formula for Erdős 687(i).
