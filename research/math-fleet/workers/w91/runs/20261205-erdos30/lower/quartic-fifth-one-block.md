# A one-block certificate for a fifth extra empty site

Let \(q\ge5\), \(E=\mathbb F_{q^2}\), and let \(x\) generate \(E^\times\). Write \(t=x+x^q,\ n=x^{q+1}\). Suppose
\[
nt^2-n^2-n-t=0,\qquad G=t^3-5nt+n+n^2\ne0.
\]
The previously established construction gives a Bose ruler of order \(q^2-1\) with \(q\) marks and at least \(2q+2\) consecutive empty sites. The following two explicit tests suffice for a gap of at least \(2q+3\). They use \(O(q)\) field operations per supplied generator and do not require the cyclic discrete logarithm of \(x\). The uniform existence of a generator passing such a test for every sufficiently large \(q\) is open. [Four-site quartic construction](bose-primitive-quartic.md)

## A unique possible support block

Set \(D=2q+3\), \(L=2q-1\). A gap of length \(m\) is a consecutive empty arc between occupied endpoints at directed distance \(m+1\). The quartic secant identities rule out **each** gap of length \(2q-1,2q,2q+1\): for endpoint distances \(2q,2q+1,2q+2\) they force, respectively, an occupied interior site at exponents \(q+2,2,q+1\). Given any occupied pair with these distances, the forced mark belongs to the same affine line, so the conclusion does not require the gap to be maximal. [Endpoint secant identities](bose-primitive-quartic.md)

If the largest empty length equals \(2q+2=D-1\), a gap with that length is unique since a nonzero directed difference occurs at most once among ordered Bose marks. Choose the trace-one phase with endpoints at 0 and \(D\). Such a phase is unique even before knowing whether this endpoint pair bounds a gap. Indeed \(x^D=n^2 x\); the conditions
\[
\operatorname{Tr}(z)=1,\qquad
\operatorname{Tr}(zx)=n^{-2}
\]
uniquely determine \(z\in E^\times\) by trace-pairing nondegeneracy and linear independence of \(1,x\). Define
\[
u_0=1,\quad u_1=n^{-2},\quad u_{j+2}=t u_{j+1}-n u_j,\qquad a_j=1-u_j.
\]
Then \(u_j=\operatorname{Tr}(zx^j)\) and \(a_0=a_D=0\). If any \(a_j=0\) for \(1\le j<D\), the unique directed pair is obstructed in its interior and the largest gap must already be at least \(2q+3\).

For the remaining case assume \(a_1,\ldots,a_{D-1}\ne0\). Let
\[
P_K(s)=\prod_{i=0}^{K-1}(1-\operatorname{Tr}(sx^i)),\qquad
S_K=\sum_{s\in E^\times}P_K(s).
\]
If the largest gap equals \(D-1\), every gap shorter than it has length at most \(L-1\). The phases \(s\) with \(P_L(s)\ne0\) are therefore exactly \(zx^j\), \(1\le j\le4\), since \(D-L=4\). This choice of window removes the second, shorter support block present at window length \(2q-2\). [Earlier first-moment obstruction](quartic-fifth-first-moment.md)

## Two certificates

Define \(v_j=\prod_{i=0}^{L-1}a_{j+i}\) for \(1\le j\le4\), and put
\[
B=\sum_{j=1}^4 v_j,\qquad C=\sum_{j=1}^4 v_j a_{j+L}.
\]
Computing \(v_1\) involves \(L\) factors; the remaining products obey \(v_{j+1}/v_j=a_{j+L}/a_j\). If the four phases form the entire support, then \(B=S_L\) and \(C=S_{L+1}\) because \(P_{L+1}(s)=P_L(s)(1-\operatorname{Tr}(s x^L))\). Thus either of the following certifies a fifth extra empty site:
\[
B\ne S_L,\qquad\text{or}\qquad B=0\ \text{or}\ S_L C-S_{L+1}B\ne0.
\]
The first test fixes the block amplitude by computing its initial product. The second eliminates the amplitude: \(B,C\) may both be divided by \(v_1\) for this test alone. The clause \(B=0\) uses \(S_L\ne0\). Once an extra empty site is certified, rotating and cropping the cyclic ruler yields \(q\) integer Sidon marks in \([1,(q-1)^2-5]\).

Both field totals have existing independent formulas. The one-omission formula is
\[
S_L=-G/\big((t^2-4n)t\big)\ne0 .
\]
Here \(t\ne0\) and \(t^2-4n=(x-x^q)^2\ne0\) by primitivity. For \(L+1=2q\), the published-in-branch two-omission coefficient \(H\) gives \(S_{2q}=-1-x^{q(2q-1)}H\). The earlier file states the average over \(E^\times\); multiplication by \(|E^\times|=-1\) in the field gives this sum. Its explicit formula uses \(q-1\) terms, and a running pair of powers suffices. The proof is valid for any prime power \(q\ge5\). [One-omission formula](bose-exceptional-curve.md) · [Two-omission formula](bose-two-omissions.md)

## Prime-field replay

The program enumerates every suitable conjugate pair by its trace and norm. It checks irreducibility of \(X^2-tX+n\), the precise multiplicative order of \(X\) modulo that polynomial, and both quartic tests. Independently of the two certificates, it computes exact gaps and both complete field sums over all \(q^2-1\) phases by periodic sliding products. Whenever the scalar tests are needed, the quadratic-field formula for the two-omission moment agrees with this independently counted scalar. [Replay program](verify_fifth_one_block.py)

~~~~sh
python3 -B verify_fifth_one_block.py --limit 127
~~~~

Across all 29 primes from 5 to 127, 225 primitive nonexceptional conjugate pairs occur. There are 183 direct interior hits. For the other 42 pairs, 38 satisfy both moment tests, two satisfy only the zeroth-moment test and one satisfies only the ratio test. The unique remaining pair is \(q=5,t=1,n=2\), with exact maximal gap 12. Of the tested prime fields, only \(q=7\) has no eligible quartic pair; the separately recorded unrestricted ruler there has a 19-site gap. Thus for **each prime \(7\le q\le127\)** this supplies an integer Sidon set of size \(q\) in \([1,(q-1)^2-5]\). In fact every eligible quartic pair in the tested range other than the \(q=5\) pair passes at least one test. [Exact replay output](fifth-one-block-replay.json) · [Unrestricted small constructions](bose-primitive-quartic.md)

The two certificates have distinct content even after the simple interior check. At \(q=29,t=4,n=18\) only the ratio test succeeds; the actual maximal gap is 94. At \(q=19,t=8,n=2\) only the zeroth-moment test succeeds; the actual gap is 76. For larger \(q\), a vanishing determinant and matching zeroth moment leave the question open for that generator. This finite ordinary computation does not establish the full Erdős 30 estimate.
