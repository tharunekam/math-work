# One new element gives the staircase lower bound at every positive integer

Let \(U\) consist of the nonnegative integers with base-four digits 0 and
1, put \(E=\{4^j:j\ge0\}\), and let \(S=U\cup(2U+E)\). Define
\(h(n)=2(\lfloor\log_4 n\rfloor+1)\) for \(n\ge1\).
The enlarged set \(S'=S\cup\{2\}\) satisfies \(r_{S'}(n)\ge h(n)\)
for every \(n\ge1\), with equality on a set of natural density one.

By the [digit calculation](staircase-deficit.md), the only deficient
rows of \(S\) are 2 and 8, each short by one ordered representation.
The new element 2 supplies two ordered pairs with 0 at the first row
and two with \(6=2\cdot1+4\in S\) at the second. A superset of \(S\)
satisfying the bound at 2 must contain 2, since the only other possible
representation is \((1,1)\). At \(n=1\), equality remains exact.

## Counting the points and the changed rows

For every \(m\ge0\),

\[
|S\cap[0,4^m)|=(m+1)2^m-m.
\]

For \(m=0\) the only element in the interval is 0. For \(m\ge1\),
there are \(2^m\) length-\(m\) words in \(U\), including leading zeros.
Their maximum is \((4^m-1)/3\). Every \(2u+4^j\) with such a word \(u\)
and \(0\le j<m\) lies below \(4^m\), since
\(2(4^m-1)/3+4^{m-1}<4^m\). Every element of \(2U+E\) below \(4^m\)
arises this way. Its unique odd digit identifies \(j\), so these
\(m2^m\) elements are distinct. Exactly the \(m\) powers \(4^j\) also
belong to \(U\).

It follows by monotonicity between successive powers that
\(|S\cap[0,N)|=\Theta(\sqrt N\log N)\). The changed rows of \(S'\) lie
in \((2+S)\cup\{4\}\), giving \(O(\sqrt N\log N)\) changes below \(N\).
This proves the density-one assertion from the density-one equality for
\(S\). In particular, if \(X_S(N)\) is the count below \(N\) of positive
rows where \(r_S(n)\ne h(n)\), then
\(\lvert X_{S'}(N)-X_S(N)\rvert=O(\sqrt N\log N)\).
The established order
\(\Theta(N^{\log_4 3}(\log N)^2)\) for \(X_S(N)\) therefore also holds
for \(X_{S'}(N)\).

## How many representations occur on the exceptional rows?

For \(T\) equal to \(S\) or \(S'\), put
\(M_T(N)=\sum_{0\le n<N}r_T(n)\). Every two elements of \(T\) below
\(\lfloor N/2\rfloor\) contribute to this sum, and every pair counted
has both entries below \(N\). The estimates above give

\[
M_T(N)=\Theta\bigl(N(\log N)^2\bigr).
\]

The positive rows where \(r_T(n)=h(n)\) contribute \(O(N\log N)\).
Consequently a proportion tending to one of the ordered pairs with
sum below \(N\) occur on the density-zero set of exceptional rows.
