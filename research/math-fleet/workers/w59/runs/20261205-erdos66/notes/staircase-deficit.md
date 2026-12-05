# The only positive rows below the staircase are 2 and 8

Let \(U\) consist of the nonnegative integers with base-four digits in
\(\{0,1\}\). Put \(E=\{4^j:j\ge0\}\), \(B=2U+E\), and \(S=U\cup B\).
Write \(r_C(n)\) for the number of ordered representations of \(n\) in
\(C+C\). For \(n>0\), put \(h(n)=2(\lfloor\log_4 n\rfloor+1)\).
Then \(r_S(2)=1\), \(r_S(8)=3\), and \(r_S(n)\ge h(n)\) at every other
positive integer. More precisely, for every \(i\ge2\),

\[
r_S(2\cdot4^i)=2i+5.
\]

## Accounting for overlap

A member of \(B\) has one odd base-four digit. That position uniquely
determines the shift \(4^j\) in \(2u+4^j\). Thus \(U\cap B=E\).
Every nonnegative integer uniquely splits as \(a+2u\) with \(a,u\in U\),
by splitting each base-four digit into its low and high binary digits.
Consequently, each \(4^j\le n\) gives exactly one ordered
\((a,b)\in U\times B\) with \(a+b=n\). Counting in both orientations gives

\[
r_S(n)=h(n)-r_E(n)+r_{U\setminus E}(n)+r_{B\setminus E}(n).
\]

Indeed the two oriented mixed counts cover every ordered representation
except pairs internal to either exclusive part, and count \(E\times E\)
twice. When \(r_E(n)=0\) the displayed identity gives the desired bound. If
\(n=4^i+4^j\) with \(i\ne j\), its two base-four ones determine the
unordered pair, so \(r_E(n)=2\). Both \(0\) and \(n\) belong to
\(U\setminus E\), supplying the ordered pairs \((0,n)\) and \((n,0)\).

## Twice a power of four

For \(n=2\cdot4^i\) we have \(r_E(n)=1\). Addition in \(U+U\) has no
carries, and its only representation of \(n\) is \((4^i,4^i)\). Hence
\(r_{U\setminus E}(n)=0\). Members of \(B\setminus E\) are exactly the
uniquely represented \(2u+4^j\) with \(u\in U\) positive. To count two
such members summing to \(n\), it suffices to solve

\[
2(u+v)+4^j+4^k=2\cdot4^i,
\qquad u,v\in U,\quad u,v>0,\quad j,k\le i.
\]

When \(j=k=i\), the equation forces \(u+v=0\). When \(j=k<i\),
\(u+v=4^i-4^j\) has a digit 3, whereas every digit of \(u+v\) is at
most 2. For distinct shifts take \(j<k\). Parity gives \(j\ge1\).
The digits of \(4^i-2\cdot4^{j-1}-2\cdot4^{k-1}\) are 2 at \(j-1\),
1 at \(k-1\), and 3 at every position in the two intervals
\([j,k-2]\) and \([k,i-1]\), with zero elsewhere. Since this integer
equals \(u+v\), both intervals must be empty. Thus \(k=j+1=i\), which
requires \(i\ge2\).

Conversely, for \(i\ge2\) the digit 2 forces both \(u\) and \(v\) to
contain \(4^{i-2}\), and the digit 1 assigns \(4^{i-1}\) to exactly one
of them. These are two ordered choices for \((u,v)\). The shifts also
have two distinct orders, and their uniqueness in each member of \(B\)
ensures four distinct ordered representations. It follows that
\(r_{B\setminus E}(2\cdot4^i)\) is 0 for \(i=0,1\) and 4 otherwise.
Substitution in the overlap identity gives the stated counts.
