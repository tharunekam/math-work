# A fifth extra site for all prime powers through 65,536

For every prime power \(7\le q\le65{,}536\), there is an integer Sidon set of cardinality \(q\) in \([1,(q-1)^2-5]\). The 6,631 explicit certificates cover 6,539 primes and 92 proper powers. Their verification uses finite fields and scalar recurrences in every characteristic. [Complete certificate inventory](fifth-phases-65536.txt) · [Native replay receipt](fifth-phases-65536-replay.json)

## A certificate in arbitrary characteristic

Let \(F=\mathbb F_q\), and let \(E=F[X]/(X^2-tX+n)\) be a field whose distinguished element \(x=X\) has order \(M=q^2-1\). Select \(u,v\in F\) with \((u,v)\ne(0,0)\) and form
\[
U_0=u,\qquad U_1=v,\qquad U_{i+2}=tU_{i+1}-nU_i .
\]
If \(U_i\ne1\) for \(0\le i<L\le M\), then there is an integer Sidon set of size \(q\) in \([1,M-L]\).

To prove this, define the nonzero \(F\)-linear functional \(\ell:E\to F\) by \(\ell(a+bx)=ua+vb\). The quadratic relation gives \(U_i=\ell(x^i)\) by induction. The fiber \(\ell^{-1}(1)\) is an affine line of \(q\) elements, all nonzero. Choose \(c\) in that fiber and any nonzero \(b\in\ker\ell\). Its points are \(b(\theta+a)\), \(a\in F\), where \(\theta=c/b\notin F\): otherwise \(c\) would be in the kernel. If two products of points of the line agree, cancellation of \(b^2\) gives
\[
(\theta+a_1)(\theta+a_2)=(\theta+a_3)(\theta+a_4).
\]
Linear independence of \(1,\theta\) implies equality of the two sums and of the two products of the \(a_i\). The two monic quadratics with those sums and products coincide, so the unordered pairs coincide. The exponent set \(\{j\in\mathbb Z/M:\ell(x^j)=1\}\) is therefore Sidon and has size \(q\). The sites \(0,\ldots,L-1\) are empty. After translating the complement to \([1,M-L]\), an equality of integer sums implies the corresponding cyclic equality. Taking \(L=2q+3\) yields the stated result.

The same scalar certificate also gives a trace phase in the quadratic extension. Write \(y=x^q\). The element \(z=(v-uy)/(x-y)\) satisfies \(z+z^q=u\) and \(zx+z^qy=v\). This description also holds in characteristic two and is used by the accompanying Lean source. [Lean scalar-window theorem](BosePhaseWindow.lean)

## The eight integers in a row

The columns are \(q,p,k,h,t,n,u,v\), with one space between consecutive unsigned decimal integers. The rows are in increasing order of \(q=p^k\); every qualifying prime power in the stated interval occurs exactly once. For \(k=1\), \(h=0\), and the field elements are residues modulo \(p\). For \(k>1\), write a field element in least-significant-digit-first base-\(p\) notation so that the \(i\)-th digit is the coefficient of \(Z^i\). The base algebra is
\[
\mathbb F_p[Z]/(Z^k-\operatorname{decode}(h)).
\]
The verifier enumerates the \(q-1\) successive powers of \(Z\), checking they are distinct and nonzero and that the next power returns to 1. This proves that every nonzero element is a unit, so the \(q\)-element algebra is a field.

In its \(q^2\)-element quadratic algebra with \(X^2=tX-n\), the verifier checks \(X^M=1\) and \(X^{M/d}\ne1\) for each prime \(d\mid M\), with the distinct divisors found by trial division. This proves exact order \(M\). The resulting \(M\) distinct powers exhaust the nonzero elements, so this algebra too is a field. The final check evaluates the recurrence for every index \(0\le i<2q+3\). All assertions deal with the stated integers or exact finite-field operations. Candidate selection can use deterministic pseudorandom sampling because the verifier reads and checks the resulting explicit data independently of the sampling sequence.

## Replay

The generator and verifier use a C++17 compiler with an unsigned 128-bit integer extension for reduction of products in prime fields. Every certificate is also checked at generation time. The verification command below reads the supplied archive, enumerates the expected prime powers, checks each field and generator, and rejects missing or extra rows. [C++ source](verify_fifth_phases.cpp)

~~~~sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror verify_fifth_phases.cpp -o verify_fifth_phases
./verify_fifth_phases --verify 65536 fifth-phases-65536.txt
~~~~

To regenerate the same archive, supply the generation mode and a fresh output file.

~~~~sh
./verify_fifth_phases --generate 65536 fifth-phases-regenerated.txt
~~~~

The numerical conclusion in this note covers a finite range. The recurrence implication holds for every finite field and every permitted window length. The analytic existence of suitable fifth-site phases for all larger \(q\), and the all-\(N\) assertion of Erdős 30, remain open.
