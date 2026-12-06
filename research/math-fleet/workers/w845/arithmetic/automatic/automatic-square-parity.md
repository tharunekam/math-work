# An exact all-degree test for automatic signed partition factors

Fix positive integral weights \(w_1,\dots,w_k\), where \(W=\sum_iw_i\). The nine-weight problem has \(w_i=i\) and \(W=45\). Consider signs \(a_i(0)=1,\ a_i(n)\in\{-1,1\}\), and write
\[
 C(X)=\prod_{i=1}^k\sum_{n\ge0}a_i(n)X^{w_i n}
      =\sum_{n\ge0}c_nX^n.
\]
Suppose each row has a supplied finite \(b\)-kernel representation in the same base \(b\ge2\). That is, its states are integer sequences \(a_{i,q}\), with specified initial state, specified \(a_{i,q}(0)\), and specified transitions
\(a_{i,q}(bn+d)=a_{i,\delta_i(q,d)}(n)\).
Let \(s_i\) count these states.

**Theorem.** One can decide whether \(|c_n|\le1\) simultaneously for every \(n\), by exact rational linear algebra. Put \(R=W\prod_i s_i\). Write \(w_i=2^{e_i}u_i\) with odd \(u_i\), and set
\[
 q=\mathop{\rm lcm}_i(u_i)\cdot 2^{\lceil\log_2\sum_i 2^{e_i}\rceil},
 \qquad D=R(R+1)/2+q .
\]
If the rows fail, there is a failing index \(n<b^{D}\). For weights \(1,\ldots,9\), \(q=10,080\). When each row is given by stationary independent digit signs in base \(b\), one can take \(R=45\), independently of \(b\), so \(D=11,115\). The decision algorithm explores at most \(1+bD\) row-space tests once the linear representation has been built. This counts exact linear-algebra operations on potentially large integers and matrices. It gives no small bit-complexity bound.

**Carry representation.** Introduce the auxiliary series
\[
 X^h\prod_i\sum_{n\ge0}a_{i,q_i}(n) X^{w_i n},\qquad 0\le h<W .
\]
For a series \(F=\sum f_nX^n\), let \(\Lambda_dF=\sum_{n\ge0}f_{bn+d}X^n\). Split each input index into its low digit \(v_i\) and the remaining quotient. For all tuples of digits satisfying \(h+\sum_i w_i v_i\equiv d\bmod b\), the corresponding new state has carry \((h+\sum_iw_iv_i-d)/b\) and row states \(\delta_i(q_i,v_i)\). This carry lies in \([0,W-1]\). Thus integer matrices implement all sections on a representation of dimension \(R\). The terminal linear functional is constant-term evaluation. The initial vector, the section matrices, and this functional represent the sequence \(c_n\), with digits applied least significant first.

**Square against parity.** Over \(\mathbf F_2\), \(\sum_n c_n X^n=\prod_i(1-X^{w_i})^{-1}\). Each factor of the denominator divides a power of \(1-X^{\mathrm{lcm}(u_i)}\), and the product divides \(1-X^q\) by the choice of the power of two. Since its degree is positive, the quotient \((1-X^q)/\prod_i(1-X^{w_i})\) has degree less than \(q\). Thus the ordinary bits \(p_n=c_n\bmod2\), chosen in \(\{0,1\}\), are periodic from the start with period dividing \(q\). They have an explicit rational linear representation of dimension \(q\): a residual periodic sequence is its length-\(q\) vector, and the transition for \(d\) samples indices \(bj+d\) modulo \(q\).

For every integer \(c_n\), flatness is equivalent to \(c_n^2=p_n\). If a residual of \(c\) is represented by \(v\in\mathbb Q^R\), use all coordinates \(v_iv_j\) with \(i\le j\) to represent its square. Each section acts linearly on these quadratic coordinates because \(v\) itself transforms linearly. The output squared is also linear in them. Take the direct sum with the period representation and subtract its output. Every word in the base digits now gives \(c_n^2-p_n\) as a linear functional in dimension \(D\).

Beginning with the initial state, reject if the functional is nonzero and expand the children of each state vector independent of the previously expanded ones. Linearity implies that the resulting span is invariant after the queue empties. Vanishing on this span proves the equality at every index. At most \(D\) independent states are expanded. Alternatively, the span of words up to length \(l\) stabilizes as soon as its dimension does not increase. Starting with one vector, length at most \(D-1\) suffices to span all words. This also proves the stated counterexample bound, including all leading-zero representations.

**Stationary digit rows.** Each input sign is the product of a row-dependent sign over the digits of \(n\), using the same digit rule at each place and assigning \(+1\) to digit zero. Let \(A_i(z)=\sum_{j=0}^{b-1}a_i(j)z^j\) and \(P(X)=\prod_iA_i(X^{w_i})\). Then \(C(X)=P(X)C(X^b)\). A residual has the form \(V(X)C(X)\), initially \(V=1\). Its section is \(C(X)\Lambda_d(PV)\). As \(\deg P=W(b-1)\), all the multipliers \(V\) have degree at most \(W-1\). Thus \(R=W\). The same test applies if the rows share a periodic sequence of positional radices and each row's digit-sign rules repeat on that period: regard the period as one digit in the product base.

**Reproduction.** The standalone program implements the stationary version with BigInt coefficients, computes the periodic bits directly, and uses fraction-free elimination. Run it without arguments for two examples, or supply a JSON file with `weights`, `digitSigns`, and optional `prefixLength`. The latter sets the length of an independent initial product check. With that check disabled, the program certifies infinite flatness for weights \(1,2,4,8\) with the binary digit rule \((+,-)\) in row 1 and \((+,+)\) in the others, after five independent states. This has a direct check: the product simplifies to \((1-X)\prod_{j\ge4}(1-X^{2^j})\). It also returns coefficient \(2\) at index \(2\) for the two all-positive binary rows of weights 1 and 2. The original nine-row existential problem still needs a successful system or an obstruction for every signing.
