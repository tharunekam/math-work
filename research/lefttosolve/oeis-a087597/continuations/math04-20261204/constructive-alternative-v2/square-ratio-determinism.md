# A uniform branching bound for fixed centered-root ratios

For relatively prime positive odd integers \(a<b\), consider the decimal words satisfying
\[
       a^2m=b^2D(m)+C,\qquad C=(b^2-a^2)/8 .
\]
This includes both triangularities at the centered-root ratio \(b:a\): the relation gives \(8m+1=b^2K\) and \(8D(m)+1=a^2K\) for a common integer \(K\), and the two values are triangular precisely when \(K\) is an integer square.

There are at most \(10\cdot2^{L-1}\) accepted words of length \(L\) for every such ratio. When \(5\mid b\), there are at most **two** words of each length, and only finitely many lengths give a triangular input. Thus the exponential growth rate of accepted words per digit, measured by the limsup of the \(L\)-th root of their count, is at most 2 in all cases, and at most 1 when \(5\mid b\). In particular it cannot reach \(\sqrt{10}\).

## Successor digits

Process the digits from units to most significant. A state consists of the current digit \(d\) and carry \(c\), initially \(c=C\). If the next digit is \(e\), the next carry must be the integer
\[
        c'=(c+b^2|d-e|-a^2d)/10 .
\]
Terminate at a nonzero digit \(d\) exactly when \(c=a^2d\). Multiplication of the recurrence by the relevant powers of ten and summation gives the stated word equation, with the terminal condition accounting for the absence of a top difference digit. Conversely every word satisfying it yields integral intermediate carries by reduction modulo successive powers of ten. The interval \([-a^2,b^2]\) contains the initial carry and is invariant. [Earlier finite carry enumerator](../pell/ratio_automaton.py)

If \(5\nmid b\), the residue \((a^2d-c)/b^2\bmod10\) uniquely specifies \(|d-e|\) in \(\{0,\dots,9\}\). At most two digits realize a specified absolute distance, proving the first bound.

Suppose \(5\mid b\). Every state on a path to acceptance must satisfy \(c\equiv a^2d\bmod5\), either from its outgoing edge or directly at its terminal condition. Thus initially there are at most two choices of \(d\), since \(a\) is a unit modulo five. Write \(h=(c-a^2d)/5\). The current transition modulo two gives \(e\equiv c\bmod2\), because both squared coefficients are odd and \(|d-e|\equiv d-e\bmod2\). Also,
\[
       2c'=h+(b^2/5)|d-e|\equiv h\pmod5
\]
since \(25\mid b^2\). The next state must itself satisfy \(c'\equiv a^2e\bmod5\), including when it terminates. Hence \(e\equiv h/(2a^2)\bmod5\). Together these two congruences determine the next digit uniquely. This uses the necessary condition at the *next* state; counting all formally integral one-step transitions would overestimate the branching.

Each start now has one possible digit stream until it stops or repeats a state. Finitely many states imply that any infinite stream is eventually periodic. A fixed accepting position on a cycle of length \(h\) yields words obtained by prepending copies of a fixed width-\(h\) block. Thus their integer values have the form \(m_n=A10^{hn}+B\), with \(A>0\), and both coefficients have denominators dividing \(10^h-1\). For example this follows by summing the added decimal blocks at positions separated by \(h\) digits. In particular \(1+8B\) has an odd numerator when expressed over the odd denominator \(10^h-1\), so it is nonzero. If infinitely many such \(m_n\) were triangular, the [square-at-powers lemma](../pell/sparse-exponents.md) would make the polynomial \(8A Y+(1+8B)\) a rational polynomial square, since its constant term is nonzero. A polynomial of degree one cannot be a square. There are finitely many starts and accepting positions on their cycles, proving finiteness for the full fixed ratio. This gives no effective largest exception in general.

## Complete seeded example

For \(a=1,b=5\) the equation is \(m-25D(m)=3\), and \(K=(8m+1)/25\). Its two possible starting digits are 3 and 8. The following is the complete list of states until first return, in units-first order. Acceptance is exactly \(d=c\ne0\).

| Start | States before the cycle | Cycle in forward order |
|---|---|---|
| 3 | Empty | \((3,3),(5,5),(5,0),(2,7)\) |
| 8 | \((8,3),(7,2),(2,12),(6,11),(3,8),(8,13),(3,13),(1,6),(8,18)\) | \((6,6),(0,15),(9,24),(4,14)\) |

In the first stream the one-digit acceptance is \(m=3\), giving \(D(m)=0\) and \(K=1\). The two-digit acceptance is 53. Every longer accepted integer has units-first digits 355 and hence also equals \(53\bmod125\). For all these acceptances after 3 one has \(K\equiv(8\cdot53+1)/25\equiv2\bmod5\), a nonsquare.

In the second stream the first accepted integer is \(m_0=6813836278\). The others arise by prepending copies of 6490. Since \(11\mid6490\), every accepted \(m\) is congruent to \(m_0\bmod11\), and \(K\equiv(8m_0+1)/25\equiv8\bmod11\). The squares modulo eleven are \(0,1,3,4,5,9\). Thus **\(m=3\) is the unique simultaneous triangular word of this ratio**. Equivalently, among nonnegative indices \(n\), the only solution of \(D(T_{5n+2})=T_n\) is \(n=0\).

The counting bound for \(5\nmid b\) alone gives no finiteness result for integer squares. For example the [branching \(11:3\) orbit](centered-word-construction.md) belongs to this second class. Neither the fixed-ratio bounds nor the seeded example settle the unrestricted infinitude problem.
