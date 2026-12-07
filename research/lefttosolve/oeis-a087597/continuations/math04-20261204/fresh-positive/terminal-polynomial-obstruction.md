# Finiteness for polynomially varying centered terminal roots

Let \(R\in\mathbb Z[X]\) be nonconstant. For at most finitely many \(k\ge0\), the value \(r=R(10^k)\) can be odd and admit a triangular terminal state. Here admission means the following. With \(a=((9-r^2)/8)\bmod10\) and \(E=(9-r^2)/8-a\), reading the signed word \(E\) from units digit \(a\) produces unsigned value \(B=5s(s+1)\) for some integer \(s\ge0\). This includes terminal roots not divisible by three. The result does not bound the largest exceptional exponent or exclude irregularly varying terminal roots.

If \(R(0)\) is even there are no odd values at positive exponents. Otherwise choose a large fixed exponent shift \(H\) so \(80\mid10^H\). Write \(P(X)=R(10^H X)\), all of whose positive-degree coefficients are divisible by eighty. Then \(a=((9-P(0)^2)/8)\bmod10\) is the same units digit at every positive integral decimal power. The signed polynomial
\[
    E(X)=(9-P(X)^2)/8-a
\]
has integer coefficients, including its constant. Reading a signed integer from an initial digit gives a finite chain of jumps. Concretely the next digit is the unique digit \(d'\equiv d+e\pmod {10}\); replace \(e\) by \((e-(d'-d))/10\) and continue until it is zero. Termination follows since for \(|e|>1\) the size strictly decreases except possibly a single boundary step at \(|e|=1\); at \(e=1,d=9\) or \(e=-1,d=0\) the carry persists one step and then vanishes.

Read the finitely many coefficients of \(E\) in order of increasing degree, carrying the current digit between them. Let \(B_i\ge0\) be the unsigned word read at coefficient \(i\). For sufficiently large \(k\), every finite word fits strictly inside its block of \(k\) positions. Each intervening high coefficient of \(E(10^k)\) is initially a multiple of \(10^k\), so it cannot affect any lower step of this signed-digit recursion. The zero jumps between groups preserve the current digit. Consequently the terminal unsigned value at \(P(10^k)\) is exactly \(B(10^k)\) for \(B(X)=\sum_iB_iX^i\). A nonzero signed coefficient cannot have an all-zero unsigned word.

If infinitely many admissible \(k\) existed, \(1+4B(10^k)/5=(2s+1)^2\) would be a rational square infinitely often. Since \(B(0)\ge0\), the constant of this polynomial is nonzero. The [square-at-powers lemma](../pell/sparse-exponents.md) therefore gives a rational polynomial square, equivalently \(B=5S(S+1)\) for some rational polynomial \(S\). The degree of \(B\) is \(2\deg P\), as its highest signed group equals \(-a_d^2/8\), where \(a_d\) is the leading coefficient of \(P\). Thus this group's unsigned value is \(5b^2\) for the nonzero rational leading coefficient \(b\) of \(S\).

For any nonzero signed and unsigned word of the same jumps there is a prime \(p\in\{2,5\}\) at which their valuations agree: delete all common low zero digits and inspect the nonzero units digit and its signed version. At this prime the proposed leading values satisfy
\[
     2v_p(a_d)-3v_p(2)=2v_p(b)+v_p(5).
\]
The left and right sides have opposite parity both at two and at five. This contradiction proves finiteness. The same argument applies to any rational polynomial that becomes integral after replacing \(X\) by \(10^H X\) and has odd integral constant. No bound on the new digit start or end was required.
