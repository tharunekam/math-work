# Fourier moments of queries in high-density direction programs

Consider square-free subgraphs of the \(n\)-cube and a set \(H\) of \(h\) directions with mean density greater than \(1/2+\epsilon\), \(0<\epsilon<1/2\). Suppose each row in \(H\) is a program over a fixed finite nilpotent group \(G\). Each instruction queries a Boolean function on transverse bits. A function may be reused without restriction; let \(\mathcal Q_i\) contain the distinct queries in row \(i\). For \(r\ge1\) define
\[
 W_r(i,g)=\sum_A {|A\cap(H\setminus\{i\})|\choose r}\,\widehat g(A)^2,
 \qquad g\in\mathcal Q_i ,
\]
where \(g\) takes values \(0,1\) and the uniform Walsh coefficients use characters \((-1)^{\sum_{j\in A}x_j}\).

**Finite theorem.** For each fixed \(G,r,\epsilon\) there are \(m>r\) and \(c>0\), independent of \(h,n\), such that whenever \(h\ge m\),
\[
 \frac1h\sum_{i\in H}\sum_{g\in\mathcal Q_i}W_r(i,g)
 \ \ge\ c{h-1\choose r}.
\]
A fixed finite list of nilpotent program factors with a joint Boolean readout satisfies the same statement. The theorem bounds the complexity of the actual queries even if their outputs are individually balanced or each coordinate is read many times.

Choose a random \(m\)-face by selecting free axes \(S\) uniformly from the \(m\)-subsets of \(H\) and freezing all outside bits uniformly. Conditional on \(i\in S\), a query restricts to \(m-1\) effective free bits. For any fixed such \(S\), orthogonality over the outside assignment \(z\) gives
\[
 \mathbb E_z\sum_{|B|\ge r}\widehat{g|_{S,z}}(B)^2
 = \sum_{|A\cap S|\ge r}\widehat g(A)^2.
\]
This follows by collecting coefficients with \(A\cap S=B\) and expanding the squared sum; distinct outside characters are orthogonal. Every nonzero coefficient on the left has magnitude at least \(2^{-(m-1)}\). Consequently the probability that the restricted query has real degree at least \(r\), averaged over \(S,z\) conditional on \(i\in S\), is bounded by
\[
 4^{m-1}\frac{{m-1\choose r}}{{h-1\choose r}}\, W_r(i,g).
\]
Indeed \(1_{|A\cap S|\ge r}\le {|A\cap S|\choose r}\), whose mean is the displayed binomial factor times \({|A\cap(H\setminus\{i\})|\choose r}\).

A Boolean query of real multilinear degree \(<r\) also admits a polynomial of degree \(<r\) over every prime field: the unique multilinear polynomial in the \(0,1\) basis has integer coefficients by Möbius inversion on subsets, and the invertible real change from Walsh characters preserves degree. Reduce the integer coefficients modulo the prime. When all selected queries have low degree on the same face, the group-algebra argument in *group_program_rows.md* gives bounded mixed-field degree for all rows there. Choose \(m\) large enough that the resulting square-free face has density at most \(1/2+\epsilon/2\). The density comparison in *literal_term_programs.md* forces the probability of at least one exceptional query to exceed \(\epsilon/(1-\epsilon)\). A union bound over selected rows and their distinct queries proves the theorem with \(c=\epsilon/[(1-\epsilon)m4^{m-1}{m-1\choose r}]\).

## Constant-depth circuits as queries

Suppose a direction uses at most \(n^a\) distinct queries, each computed by a depth-\(D\) Boolean circuit with unbounded fan-in AND and OR, negated inputs, and size at most \(M_n\), where \(D,a\) are fixed. A fixed final modular sum of the query bits is one example of a nilpotent program; the program length and number of repeated calls are unrestricted. This class includes a top parity gate over polynomially many constant-depth circuits, even though the resulting row can have total influence proportional to \(n\).

The classical Linial–Mansour–Nisan Fourier tail estimate implies, for every fixed \(r,D\),
\[
 \sum_A {|A|\choose r}\widehat g(A)^2
 \le C_{r,D}\bigl(1+\log(2M_n)\bigr)^{Dr}.
\]
For clarity, the depth-\(D\) tail at level \(t\) is at most \(\min\{1,C_D M_n\exp(-c_D t^{1/D})\}\). Sum this tail using the successive differences of \({t\choose r}\), splitting at \(t=(2\log(2C_D M_n)/c_D)^D\). Above the split, bound the tail by \(\exp(-c_D t^{1/D}/2)\) times a constant; below, sum to \(O_{r,D}((1+\log(2M_n))^{Dr})\). The standard sign-valued convention changes nonconstant coefficients by a fixed factor. [Linial, Mansour and Nisan (1993)](https://doi.org/10.1145/174130.174138)

For the set of individually high rows with this complexity, the finite theorem gives
\[
 h=O_{r,G,\epsilon,D}\!\left(1+n^{a/r}(1+\log(2M_n))^D\right)
\]
for every fixed \(r\), including when \(h<m\) by increasing the constant. With polynomial-size or quasipolynomial-size query circuits, the high row count is \(n^{o(1)}\). More generally, if \(\log(2M_n)\le n^\alpha\) with fixed \(\alpha<1/D\), the number is \(o(n)\): take \(r\) with \(a/r+\alpha D<1\). Therefore square-free graphs entirely represented by these rows have limiting upper density at most one half. The argument controls one final nilpotent program on constant-depth AND/OR queries. It leaves unrestricted nesting of modular gates open.

## Approximate representations

Let the program for row \(i\) approximate its true indicator with uniform error \(e_i\), and put \(\bar e=h^{-1}\sum_{i\in H}e_i\). The expected number of disagreeing edges in the sampled face is \(m2^{m-1}\bar e\), counting each geometric edge once in its direction. On faces with neither a disagreeing edge nor a query of restricted degree at least \(r\), the program computes the exact square-free graph, to which the previous proof applies. Thus the finite conclusion takes the stable form
\[
 m\,4^{m-1}\frac{{m-1\choose r}}{{h-1\choose r}}\,
 \frac1h\sum_{i\in H}\sum_{g\in\mathcal Q_i}W_r(i,g)
 +m2^{m-1}\bar e\ >\ \frac{\epsilon}{1-\epsilon}.
\]
In particular \(o(1)\) row errors preserve the asymptotic circuit consequence. For the half-density theorem with specified depth, size exponents and surplus, it suffices that the mean error on the selected high directions is less than one fixed positive threshold determined by those parameters. Errors in either direction are allowed.

Run `node query_fourier_restriction.js` and compare stdout with `query_fourier_restriction.json`. It checks every Boolean truth table through four bits. In four variables, it constructs 5,308,416 restricted truth tables and verifies 3,145,728 exact Fourier projection identities and 3,670,016 residual-degree bounds. The asymptotic claim is a mathematical application of the cited Fourier theorem.
