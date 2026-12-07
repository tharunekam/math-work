# Leading magnitude 8000 forces a cubic coefficient of at least 15,200

In the normalized integral quartic phase \(\lvert r_4\rvert=8000\), a cubic output index must have \(s_3\ge15{,}200\) for an infinite family. All lower coefficients are unrestricted. For the original positive cubic leading coefficient \(a_3\), if \(v_5(a_3)=3q+2\), then an infinite family requires \(a_3\ge15{,}200\cdot10^{3q}\). Indeed, the phase is determined by this residue and \(a_3=10^{3q}s_3\). [Normalization and phase identification](CUBIC_COEFFICIENT_VALUATIONS.md)

## A coefficient inequality in all three phases

The generic normalized input is \(R=r+4uX+4vX^2+4gX^4\) with \(r>0\), and the output coefficients are \(s_1,s_2,s_3>0\), \(Y=2s_0+1>0\). For each nonzero signed group \(E\) and its unsigned word \(D\), the established sharp estimate gives \(|E|\le D\le19|E|\). Applying its lower side in groups 1 and 5 and its upper side in group 3 gives
\[
r|u|\le5Ys_1,\qquad 4|ug|\le10s_2s_3,\qquad
5(Ys_3+2s_1s_2)\le76|uv|.
\]
Use \((Ys_3+2s_1s_2)^2\ge8Ys_1s_2s_3\), then the second inequality, and cancel the positive factors. This yields \(r\le361v^2/|g|\). Group 6 also gives \(4|vg|\le5s_3^2\), so
\[
16|g|^3r\le9025s_3^4.
\]
[Coefficient identities](CUBIC_LEADING_COEFFICIENT.md) · [Sharp digit-word ratio](https://github.com/tharunekam/math-work/blob/895a955aa4b3eb5d9f5e12d6e213587f5022cda8/research/lefttosolve/oeis-a087597/continuations/math04-20261204/independent/digit-ratio-review.md)

Here \(|g|=2000\) and \(s_3=400C\), where \(C\) is positive and a unit modulo five. At \(s_3=6000\) the inequality would give \(r\le91{,}378{,}125\). The uniform terminal theorem gives \(r>94{,}000{,}000\). Monotonicity excludes \(C\le15\). [Root census](QUARTIC_ROOT_BOUND.md)

## The parity of the remaining coefficient

Write \(r=5\rho,\ Y=5y,\ u=50P,\ v=100V,\ s_1=10A,\ s_2=100D_0\). The established conditions give odd \(\rho,y,D_0\), equal parities for \(A,P,C\), and opposite parities for \(V,C\). Group 6 compares \(-8\epsilon V\) with \(8C^2\) up to sign modulo 20. Since \(-1\) is a square modulo five and \(C\) is a unit, \(V\) is a nonzero quadratic residue modulo five. [Reduced groups and parities](CUBIC_TERMINAL_BOUND.md)

The condition \(5\mid Y\) means \(s_0\equiv2\bmod5\). The possible residues of \(T_{s_0}\bmod100\) are \(3,28,53,78\), obtained from \(s_0\bmod200\). Compute \(t=(9-25\rho^2)/8,\ d=t\bmod10,\ e=(t-d)/10\). The first two unsigned digits from \(e,d\) depend only on \(\rho\bmod160\), since shifting \(\rho\) by 160 shifts \(t\) by a multiple of 1000. Testing all 80 odd residues gives precisely
\[
\rho\bmod160\ \in\ \{3,13,67,77,83,93,147,157\}.
\]
Each is 2 or 3 modulo five. In particular \(\rho\) is a quadratic nonresidue modulo five.

Suppose \(C\) were odd. Then \(P,A\) would be odd and \(V\) even. The second reduced pair is
\[
\big(-5(10P^2+\rho V),\ 5(A^2+5yD_0)\big).
\]
Both parenthesized expressions are even. Removing the common decimal zero and reducing the resulting sign congruence modulo five gives \(\rho V\equiv\pm A^2\bmod5\). The left side is a nonresidue, whereas the right side is zero or a quadratic residue. This contradiction proves that \(C\) is even and \(V\) is odd.

## Complete leading-word check

The unsigned top word is \(8C^2\), read from upper input digit 8. Its signed coefficient after the common decimal zeros has the form \(8V'\), where \(V'=\pm V\) is an odd unit at five. The even five-adic units from 16 through 37 are
\[
16,18,22,24,26,28,32,34,36.
\]
For each, start at digit 8 and read the unsigned word from most to least significant, keeping both possible directions of every nonzero jump that stay in \(\{0,\ldots,9\}\). No resulting signed word is eight times an odd unit at five. Independently, \(|V'|\le C^2\) follows from \(|8V'|\le8C^2\), so testing every \(V'\) in this interval and all ten lower digits verifies the converse search. At \(C=38\), this check admits signed coefficient \(8\cdot1431\) and lower digit 8. This example concerns only the top group. Hence every compatible presentation has \(C\ge38\), proving the stated lower bound.

Run `node quartic-phase-8000-leading-bound.cjs` in this directory. The receipt records the terminal residue sets and every top-word result. [Exhaustive replay](quartic-phase-8000-leading-bound.cjs) · [Exact stdout](quartic-phase-8000-leading-bound.json)
