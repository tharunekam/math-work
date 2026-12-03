# No nonpowerful positive record with at least 17 repeated prime factors

The score counts unordered factor pairs with strictly nested prime supports and with neither factor dividing the other. This is the interpretation in Michael De Vlieger's illustrated explanation of [A379773](https://oeis.org/A379773) and the Type B description in [A376687](https://oeis.org/A376687).

**Proposition.** A positive A379772 record with a prime factor occurring to exponent one has at most 16 prime factors occurring to exponent at least two. Here a prime factor is counted once, irrespective of its exponent. This proposition supplies the unbounded part of the finite record comparison.

Write \(p_i\) for the \(i\)-th prime, starting at \(p_1=2\). Orient a counted pair so that its first member has strictly smaller prime support. If the exponents of the product are \(e_i\), the exponents of the first member must belong to \(\{0,\ldots,e_i-1\}\). At least one must be zero and at least one must exceed \(e_i/2\). The first condition makes support inclusion strict. The second prevents the first member from dividing the other, and also ensures a nontrivial gcd. Strict inclusion already prevents division in the opposite direction. This gives exactly one orientation per counted pair. In particular the score is invariant under permutations and changes of the prime labels.

Consequently a record must have the smallest primes without gaps and weakly decreasing exponents. Otherwise a permutation or prime replacement produces a smaller admissible number with the same score. Two or more exponents equal to one cannot occur in a record. Deleting one of them retains the zero forced by another singleton, the same large-exponent choices, at least two prime factors, and the required cube. Thus any nonpowerful record has canonical form
\[
 N=(\prod_{i=1}^r p_i^{e_i})p_{r+1},\qquad e_1\ge\cdots\ge e_r\ge 2 .
\]
We only consider \(r\ge17\) below. For an exponent vector \(e\) having no singleton, put
\[
 A=\prod e_i,\quad B=\prod(e_i-1),\quad
 C=\prod(\lfloor e_i/2\rfloor+1),\quad D=\prod\lfloor e_i/2\rfloor .
\]
Inclusion–exclusion yields \(F_0(e)=A-B-C+D\) without a singleton and \(F_1(e)=A-C\) with a singleton. An omitted index on a product will be indicated by a subscript \(-j\).

**Exponent cap.** Put \(l_i=\min\{l\ge1:p_i^l>p_{r+1}p_{r+2}\}\) and \(u_i=2l_i+1\). Every record of this form satisfies \(e_i\le u_i\). If \(e_i\ge2l_i+2\), reduce \(e_i\) by \(l_i\), raise the exponent on \(p_{r+1}\) to two, and append \(p_{r+2}\) to exponent one. This decreases the integer by the strict inequality defining \(l_i\). It retains a cube since \(e_i-l_i\ge l_i+2\ge3\). Using the formula for \(F_1\), its score minus the old score is
\[
 (e_i-2l_i)A_{-i}-
 [\,2\lfloor(e_i-l_i)/2\rfloor-\lfloor e_i/2\rfloor+1\,]C_{-i}.
\]
For \(d=e_i-2l_i\ge 2\), the square bracket is at most \(\lceil d/2\rceil+1\le d\). Since \(C_{-i}\le A_{-i}\), the difference is nonnegative. This contradicts a strict record.

**Eliminating the remaining singleton.** In a record candidate, remove \(p_{r+1}\) and increment \(e_j\), choosing \(j=r\). The resulting number is strictly smaller because \(p_j<p_{r+1}\), and is admissible because \(r\ge2\) and the increment gives a cube. Let \(\delta=e_j\bmod 2\). Its score minus the old score is
\[
 A_{-j}-e_jB_{-j}-\delta C_{-j}+(\lfloor e_j/2\rfloor+\delta)D_{-j}.
\]
If \(e_j=2\), the negative \(C\) term vanishes. If \(e_j\ge3\), every \(e_i\ge3\) and \((\lfloor e_i/2\rfloor+1)/e_i\le3/4\). Therefore, in either case, the difference is positive as soon as
\[
 u_r\prod_{i<r}(1-1/u_i)+(3/4)^{r-1}<1. \tag{1}
\]
The replacement \(1-1/e_i\le1-1/u_i\) uses the exponent cap. For \(17\le r\le32\), exact rational arithmetic verifies (1). The maximum of the sixteen left sides is less than 0.908, attained at \(r=17\). The numerator, denominator and all \(u_i\) are in [the exact certificate](tail-certificates.json).

For \(r\ge33\) put \(P=p_{r-14}\ge p_{19}=67\). We claim \(p_{r+1}p_{r+2}<P^3\). If \(P\ge2^{31}\), Bertrand's postulate gives \(p_{r+1}\le2^{15}P\) and \(p_{r+2}\le2^{16}P\). Since \(P\) is odd, \(P>2^{31}\), proving the claim. For \(64\le P<2^{31}\), the following five blocks suffice. Each final entry bounds the sixteenth successor of \(P\): the certificate lists sixteen distinct primes strictly above the upper endpoint \(U\), the largest of which is \(V\), and \(V^2<L^3\) in every row.

| Lower endpoint \(L\) | Upper endpoint \(U\) | Largest witness \(V\) |
| ---: | ---: | ---: |
| 64 | 256 | 349 |
| 256 | 2,048 | 2,153 |
| 2,048 | 65,536 | 65,651 |
| 65,536 | 8,388,608 | 8,388,841 |
| 8,388,608 | 2,147,483,648 | 2,147,483,999 |

This proves the claim uniformly. The last fifteen \(p_i\) now satisfy \(p_i^3>p_{r+1}p_{r+2}\), so their caps are at most seven. Since all the other factors of the product in (1) are at most one, its left-hand side is bounded by
\[
 7(6/7)^{14}+(3/4)^{14}
 = {21499137256385946159\over26008445689991790592}<1 .
\]
The smaller admissible competitor therefore has strictly greater score in every remaining case, proving the proposition.

The [verification script](tail.py) uses Python integer arithmetic, rational fractions, and trial division for primality. It regenerates all sixteen cap rows and all eighty prime certificates in the accompanying JSON. The only unbounded number-theoretic input is Bertrand's postulate, available as \(\texttt{Nat.exists_prime_lt_and_le_two_mul}\) in Mathlib.
