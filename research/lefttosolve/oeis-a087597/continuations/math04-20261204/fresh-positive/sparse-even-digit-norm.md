# A decimal square construction and its ternary norm condition

Let \(m=\sum_{i=0}^{k}a_i10^i>0\) be a decimal integer with all its odd-position digits zero, numbering from the units digit. Its highest index \(k\) is even. Each interior nonzero digit contributes to both adjacent differences, the units digit to its one neighboring difference, and the highest digit to its one lower neighbor. Thus the ordinary difference integer satisfies
\[
   10D(m)=11m-a_0-10a_k10^k.
\]
The same identity gives zero if there is just one digit. For a triangular input \(m=(x^2-1)/8\) with odd positive \(x\), the necessary and sufficient triangular-output condition is existence of an odd positive \(y\) satisfying
\[
   11x^2-10y^2=80a_k10^k+1+8a_0.
\]
In particular \(y^2\equiv3a_k+1+8a_0\bmod11\), since \(k\) is even.

For a concrete infinite set of triangular inputs, choose a nonempty finite Sidon set \(S\) of nonnegative integers, meaning that all unordered pair sums, including repetitions, are distinct. Set \(F=\sum_{s\in S}100^s\), \(n=2F\) and \(m=T_n=2F^2+F\). The diagonal coefficients of \(2F^2\) are 2, the off-diagonal ones 4. At most one extra unit comes from \(F\) at any base-100 position. All base-100 digits are therefore at most 5, and all odd decimal positions are zero. Sidon sets of unbounded size exist, for example finite sets of positive powers of two; a diagonal sum has one binary bit and a distinct-element sum has two. For \(B=100^{\max S}>1\) the top term is \(2B^2\), with leading digit 2. The low digit is 0 or 3 according as \(0\notin S\) or \(0\in S\).

With \(0\notin S\), the congruence gives \(y^2\equiv7\bmod11\), impossible because the quadratic residues modulo 11 are \(0,1,3,4,5,9\). With \(0\in S\), put \(u=4(F-B)+1\), so \(x=4B+u\). The exact remaining equation can equivalently be written
\[
       (4B+11u)^2-10y^2=110u^2+25.
\]
No recurrence producing positive solutions while maintaining the decimal condition is known here.

## Large gaps

For each fixed \(\epsilon>0\), only finitely many successful pairs \(B,u\) in the units-present case satisfy \(u\le B^{1/3-\epsilon}\). The estimate uses Schlickewei's \(S\)-adic subspace theorem with \(r=n=3\), in its primitive integer-vector formulation. [Original quantitative theorem](https://www.numdam.org/item/CM_1992__82_3_245_0/) · [Explicit rational-field statement, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)

Suppose an infinite sequence of such pairs exists with \(B\) increasing. The norm equation shows \(y/B\to4/\sqrt{10}\), and
\[
  |4B+11u-\sqrt{10}\,y|
   =\frac{110u^2+25}{4B+11u+\sqrt{10}\,y}\ll u^2/B.
\]
At the real place take independent forms \(4B+11u-\sqrt{10}y,B,u\) in variables \((y,B,u)\). At both 2 and 5 take the three coordinate forms, with \(|p|_p=p^{-1}\). The product over the three places is at most a constant times \((u^2/B)\,Bu\,|B|_2|B|_5=u^3/B\), since \(B\) is supported on 2 and 5 and all other coordinates are integers. This bound is at most \(C B^{-3\epsilon}\).

To apply the primitive version, the coordinate gcd divides \(\gcd(B,u)=5\), since \(u\equiv5\bmod400\). Division by this gcd leaves the product of all forms unchanged, by homogeneity and \(|5|_\infty|5|_2|5|_5=1\). The primitive vector has sup norm comparable to \(B\). The theorem therefore puts these primitive vectors, and hence the original ones, into finitely many proper rational linear subspaces. On an infinite subsequence there is a single nonzero rational linear relation \(ay+bB+cu=0\). Divide by \(B\): its limit is \(4a/\sqrt{10}+b=0\), forcing \(a=b=0\) by irrationality. Then \(cu=0\), impossible. This proves the finite large-gap assertion. It does not exclude successful supports growing at moderate rates.

For nested prefixes of a single infinite Sidon set, consecutive exponent gaps tend to infinity: two repeated positive differences would give two distinct representations of one pair sum. Consequently \(F/B\to1\) and any successful output roots must have \(y/B\to4/\sqrt{10}\). The construction supplies infinitely many triangular inputs, while the extra simultaneous triangularity remains unresolved for the units-present moderate-gap case.
